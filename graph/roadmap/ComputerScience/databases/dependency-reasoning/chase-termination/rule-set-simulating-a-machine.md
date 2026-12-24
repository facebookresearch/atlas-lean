# The rule set that simulates a machine with emergency brakes

To a machine $M$ with a designated state $q_r$ the source attaches a finite rule set $R_M$ whose restricted chase, started on the database $D_\rho$ that encodes a configuration $\rho$, simulates the runs of $M$ on $\rho$; each new term is tied to an *emergency brake*, a term $w$ that the chase can mark real by deriving $\mathsf{Real}(w)$; once a brake created during the chase is real, only rules without existential variables can still add atoms whose last argument is that brake (Proposition 42 of the source).

Fix a [machine](non-recurrence-through-a-machine-state.md) $M = \langle Q, \Gamma, \delta \rangle$ and a state $q_r \in Q$, and write $\Gamma_\sqcup = \Gamma \cup \{\sqcup\}$. Rules and databases are as on [restricted chase sequences](restricted-chase-sequences.md); universal quantifiers are left out.

**Predicates.** A binary predicate $\mathsf a$ for each $a \in \Gamma_\sqcup$ (the symbol in a cell) and a binary predicate $\mathsf q$ for each $q \in Q$ (the state, at the head cell); ternary predicates $\mathsf F$ (the same cell one step later) and $\mathsf R$ (the next cell to the right); binary predicates $\mathsf{CL}$ and $\mathsf{CR}$ (cells still to be copied to the left and to the right); a unary predicate $\mathsf{Real}$, a binary predicate $\mathsf{NextBr}$ and a unary predicate $\mathsf{Brake}$ for the brakes; and a predicate $\mathsf{End}$ for the last cell, used with two arguments. The last argument of an atom is usually a brake. For terms $x$ and $w$ write

$$
\beta(x, w) = \mathsf F(x, w, w) \wedge \mathsf R(x, w, w) \wedge \mathsf{Real}(x) \wedge \mathsf{Brake}(w).
$$

**Brake rules.**

$$
\mathsf{Brake}(w) \to \bigwedge_{a \in \Gamma_\sqcup} \mathsf a(w, w) \wedge \bigwedge_{q \in Q} \mathsf q(w, w) \wedge \mathsf F(w, w, w) \wedge \mathsf R(w, w, w) \wedge \mathsf{CL}(w, w) \wedge \mathsf{CR}(w, w) \wedge \mathsf{Real}(w) \wedge \mathsf{NextBr}(w, w)
$$

$$
\beta(x, w) \wedge \mathsf{NextBr}(w, w') \to \beta(x, w')
$$

**Moves from a state other than $q_r$.** For all $q \in Q \setminus \{q_r\}$, $q' \in Q$ and $a, b, c \in \Gamma_\sqcup$ with $\langle q', b, \mathrm R \rangle \in \delta(q, a)$, the rule

$$
\mathsf q(x, w) \wedge \mathsf a(x, w) \wedge \mathsf R(x, y, w) \wedge \mathsf c(y, w) \wedge \beta(x, w) \wedge \beta(y, w) \to \exists x' y'.\ \mathsf{q'}(y', w) \wedge \mathsf c(y', w) \wedge \mathsf b(x', w) \wedge \mathsf{CL}(x', w) \wedge \mathsf{CR}(y', w) \wedge \mathsf R(x', y', w) \wedge \mathsf F(x, x', w) \wedge \mathsf F(y, y', w) \wedge \beta(x', w) \wedge \beta(y', w),
$$

and, when $\langle q', b, \mathrm L \rangle \in \delta(q, a)$, the rule

$$
\mathsf q(x, w) \wedge \mathsf a(x, w) \wedge \mathsf R(y, x, w) \wedge \mathsf c(y, w) \wedge \beta(x, w) \wedge \beta(y, w) \to \exists x' y'.\ \mathsf{q'}(y', w) \wedge \mathsf c(y', w) \wedge \mathsf b(x', w) \wedge \mathsf{CL}(y', w) \wedge \mathsf{CR}(x', w) \wedge \mathsf R(y', x', w) \wedge \mathsf F(x, x', w) \wedge \mathsf F(y, y', w) \wedge \beta(x', w) \wedge \beta(y', w).
$$

**Moves from $q_r$.** For all $q' \in Q$ and $a, b, c \in \Gamma_\sqcup$ with $\langle q', b, \mathrm R \rangle \in \delta(q_r, a)$, the rule

$$
\mathsf{q_r}(x, w) \wedge \mathsf R(x, y, w) \wedge \mathsf a(x, w) \wedge \mathsf c(y, w) \wedge \beta(x, w) \wedge \beta(y, w) \to \exists x' y' w'.\ \mathsf{q'}(y', w') \wedge \mathsf c(y', w') \wedge \mathsf b(x', w') \wedge \mathsf R(x', y', w') \wedge \mathsf F(x, x', w') \wedge \mathsf F(y, y', w') \wedge \mathsf{CL}(x', w') \wedge \mathsf{CR}(y', w') \wedge \beta(x', w') \wedge \beta(y', w') \wedge \mathsf{NextBr}(w, w'),
$$

and, when $\langle q', b, \mathrm L \rangle \in \delta(q_r, a)$, the rule

$$
\mathsf{q_r}(x, w) \wedge \mathsf R(y, x, w) \wedge \mathsf a(x, w) \wedge \mathsf c(y, w) \wedge \beta(x, w) \wedge \beta(y, w) \to \exists x' y' w'.\ \mathsf{q'}(y', w') \wedge \mathsf c(y', w') \wedge \mathsf b(x', w') \wedge \mathsf R(y', x', w') \wedge \mathsf F(x, x', w') \wedge \mathsf F(y, y', w') \wedge \mathsf{CL}(y', w') \wedge \mathsf{CR}(x', w') \wedge \beta(x', w') \wedge \beta(y', w') \wedge \mathsf{NextBr}(w, w').
$$

These two rules differ from the previous two only by the new brake $w'$.

**Copy and end rules.** For each $a \in \Gamma_\sqcup$, the rules

$$
\mathsf{CR}(x', w') \wedge \mathsf F(x, x', w') \wedge \mathsf R(x, y, w) \wedge \mathsf a(y, w) \wedge \beta(x, w) \wedge \beta(x', w') \wedge \beta(y, w) \to \exists y'.\ \mathsf F(y, y', w') \wedge \mathsf R(x', y', w') \wedge \mathsf a(y', w') \wedge \mathsf{CR}(y', w') \wedge \beta(y', w')
$$

$$
\mathsf{CL}(x', w') \wedge \mathsf F(x, x', w') \wedge \mathsf R(y, x, w) \wedge \mathsf a(y, w) \wedge \beta(x, w) \wedge \beta(x', w') \wedge \beta(y, w) \to \exists y'.\ \mathsf F(y, y', w') \wedge \mathsf R(y', x', w') \wedge \mathsf a(y', w') \wedge \mathsf{CL}(y', w') \wedge \beta(y', w')
$$

copy the cells away from the head, and the rule

$$
\mathsf{CR}(x', w') \wedge \mathsf F(x, x', w') \wedge \mathsf{End}(x, w) \wedge \beta(x, w) \wedge \beta(x', w') \to \exists y'.\ \mathsf R(x', y', w') \wedge \mathsf{\sqcup}(y', w') \wedge \mathsf{End}(y', w') \wedge \beta(y', w')
$$

adds one blank cell at the right end at each step. The rule set $R_M$ consists of all these rules.

**Configuration databases.** For a [configuration](non-recurrence-through-a-machine-state.md) $\rho = \langle n, t, p, q \rangle$ of $M$, with distinct constants $c_1, \dots, c_{n+1}$ and $w_1$ and with $a_i = t(i)$,

$$
D_\rho = \{\mathsf R(c_i, c_{i+1}, w_1), \mathsf{a_i}(c_i, w_1) : 1 \le i \le n\} \cup \{\mathsf q(c_p, w_1), \mathsf{\sqcup}(c_{n+1}, w_1), \mathsf{End}(c_{n+1}, w_1)\} \cup \bigcup_{1 \le i \le n+1} \beta(c_i, w_1),
$$

reading each $\beta(c_i, w_1)$ as the set of its four atoms. For a word $u \in \{0, 1\}^*$, $D_u$ is $D_\rho$ for the starting configuration $\rho$ of $M$ on $u$.

**Brakes and state atoms.** In a fact set $F$ over these predicates, a *brake* is a term $w$ with $\mathsf{Brake}(w) \in F$. A *state atom* of $F$ is an atom $\mathsf q(x, w) \in F$ with $q \in Q$ and $x$ not a brake. A state atom $A$ *precedes* a state atom $A'$, written $A \prec A'$, if some trigger, with substitution $\sigma$ and rule body $B$, has $A \in \sigma(B)$ and $A'$ in its output.

## Depends on

- [Non-recurrence of a nondeterministic Turing machine through a state](non-recurrence-through-a-machine-state.md), for machines and configurations
- [Restricted chase sequences and their termination](restricted-chase-sequences.md), for rules, databases and triggers

## Proof depends on

None.

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, "Restricted Chase Termination: You Want More than Fairness", *Proceedings of the ACM on Management of Data* 3(2) (PODS 2025), Article 109, 2025, <https://doi.org/10.1145/3725246>; read as arXiv:2505.16551v1, <https://arxiv.org/abs/2505.16551v1>: Section 4 ("Knowledge base termination"), the paragraphs on the schema and on the reduction with Definition 14 and the rules listed after it, and Definition 20; Proposition 42 and the proof of Lemma 43 in the appendix for brakes; in the numbering of that version.
