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

Here and below the sizes are those of nonempty blocks, $n\ge 1$; no nullary parallel command is specified. Execution at size $n$ is interleaving in $B(n)$. An assignment is atomic. An await can step only when its guard holds, and then executes its body in that step.

A state $s\in\Sigma$ has one natural number per program variable. Write $s(a)$ for the value of an instantiated expression $a$ in that state. For an array $y$, the stored number codes a finite sequence, with effective encoding and extraction. The read $y[a]$ selects the component at the index given by $a$. The assignment $y[a_0]:=a_1$ replaces component $s(a_0)$ by $s(a_1)$ and stores the new sequence code in $y$, evaluating both expressions in the old state. This clause describes access to an existing component, not a convention for out-of-range indices.

## Depends on

- [Owicki–Gries proof system with auxiliary variables](owicki-gries-system-with-auxiliary-variables.md)

## Proof depends on

None.

## Sources

- L. Prensa Nieto, [*Completeness of the Owicki-Gries System for Parameterized Parallel Programs*](https://www-sop.inria.fr/lemme/Leonor.Prensa/publications/Compl.dvi.gz), FMPPTA at IPDPS 2001, author copy, §1, p. 1 (concrete block), §2.1, pp. 2–3 (grammar and substitution), §2.2, pp. 3–4 (states, interleaving and array update). [IEEE proceedings edition](https://doi.org/10.1109/IPDPS.2001.925138), pp. 1534–1541 (not read; unverified).
