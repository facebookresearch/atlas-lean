# Instantiation of a parameterized parallel program

A component scheme $S$ has two distinguished symbols $j,m$ for a component index and a component count. Besides these parameters it uses finite sets of simple variables $x$ and array variables $y$. With $N$ a natural number, the arithmetic expressions $a$ and tests $b$ have the forms

$$
\begin{aligned}
a &::= j \mid m \mid N \mid x \mid y[a] \mid a+a \mid a-a \mid a\cdot a,\\
b &::= \mathrm{true} \mid b\land b \mid \neg b \mid \exists x.\,b \mid a\le a.
\end{aligned}
$$

Build $S$ from assignments $x:=a$ and $y[a_0]:=a_1$, sequencing, conditionals, while loops and guarded atomic regions $\mathbf{await}\ b\ \mathbf{then}\ T\ \mathbf{end}$. The body $T$ is a sequential program, possibly $\mathbf{skip}$ (which leaves the state unchanged), containing neither a loop nor an await. A *wait* $\mathbf{wait}\ b\ \mathbf{end}$ abbreviates $\mathbf{await}\ b\ \mathbf{then}\ \mathbf{skip}\ \mathbf{end}$. No component contains a parallel composition.

For a natural number $n$ of components and $1\le i\le n$, form $S(i,n)$ by replacing $j$ by the numeral for $i$ and $m$ by the numeral for $n$ throughout expressions, including array indices, tests and atomic bodies. The command structure is unchanged. The family denotes the concrete blocks

$$
B(n)=\Vert_{i=1}^n S(i,n)=S(1,n)\parallel\cdots\parallel S(n,n).
$$

Here and below the sizes are those of nonempty blocks, $n\ge 1$; no nullary parallel command is specified. Execution at size $n$ is interleaving in $B(n)$. An assignment is atomic. An await takes a single step from $s$ to $s'$ when its guard holds in $s$ and its body takes $s$ to $s'$ by sequential execution.

A state $s\in\Sigma$ has one natural number per program variable. Write $s(a)$ for the value of an instantiated expression $a$ in that state. For an array $y$, the stored number codes a finite sequence, with effective encoding and extraction. The read $y[a]$ selects the component at the index given by $a$. The assignment $y[a_0]:=a_1$ replaces component $s(a_0)$ by $s(a_1)$ and stores the new sequence code in $y$, evaluating both expressions in the old state.

**Partial transition convention.** Use the transition clauses only where their operations are defined. In particular, if the guard is true but execution of the body encounters an undefined array read or update, the await has no transition from that state. No intermediate store is visible, and no default array value is assumed.

**History instrumentation.** For the extended program of §3.1, add a fresh simple variable $z$ and allow two extra right-hand sides only in assignments to $z$. Fix an effective coding $\lceil\cdot\rceil$ of finite sequences of natural numbers by natural numbers, with effective extraction. Let $e=\lceil\,\rceil$. For $k\ge 0$ and natural numbers $a_1,\ldots,a_k,c$, set

$$
\operatorname{append}(\lceil a_1,\ldots,a_k\rceil,c)=\lceil a_1,\ldots,a_k,c\rceil.
$$

The extra assignments are

$$
z:=e,\qquad z:=\operatorname{append}(z,\lceil j,\bar x\rceil).
$$

Here $j$ instantiates to $i$ and $\bar x$ evaluates to the code of the current values of all original variables in a fixed order, using the stored codes for arrays and excluding $z$. Coding and append are primitives of the auxiliary syntax, not expressions of the original grammar.

Initialize $z:=e$ once before the block. Form $S^\ast(i,n)$ by the following replacements in $S(i,n)$, writing $L_i$ for the second assignment above with $j=i$:

- Replace each assignment $D$ outside an await, including an array update, by $\mathbf{await}\ \mathrm{true}\ \mathbf{then}\ L_i;D\ \mathbf{end}$.
- In each original await with body $T\ne\mathbf{skip}$, replace the body by $L_i;T$ without instrumenting $T$ further. Leave waits and tests unchanged.

Thus the record uses the store before the action. The log update and the action form one atomic step; if the body has no result, there is no separate log update.

## Depends on

- [Owicki–Gries proof system with auxiliary variables](owicki-gries-system-with-auxiliary-variables.md)

## Proof depends on

None.

## Sources

- L. Prensa Nieto, [*Completeness of the Owicki-Gries System for Parameterized Parallel Programs*](https://www-sop.inria.fr/lemme/Leonor.Prensa/publications/Compl.dvi.gz), FMPPTA at IPDPS 2001, author copy, §1, p. 1 (concrete block), §2.1, pp. 2–3 (grammar, substitution and atomic bodies), §2.2, pp. 3–4 (partial state transformations, sequence codes, append, interleaving and array update), §§3–3.1, p. 5 (extended state, initialization and the two replacements). [IEEE proceedings edition](https://doi.org/10.1109/IPDPS.2001.925138), pp. 1534–1541 (not read; unverified).
