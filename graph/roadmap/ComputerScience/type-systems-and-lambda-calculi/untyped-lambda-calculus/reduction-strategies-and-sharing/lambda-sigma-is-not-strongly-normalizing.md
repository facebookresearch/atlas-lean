# Melliès: typed lambda-sigma terms need not be strongly normalizing

Melliès gave a closed simply typed λ-term that has both terminating and non-terminating reductions in the λσ-calculus of explicit substitutions, so λσ does not preserve strong normalization.

**Theorem (Melliès, 1995).** The λσ-calculus of Abadi, Cardelli, Curien and Lévy has terms $a ::= \mathbf{1} \mid ab \mid \lambda a \mid a[s]$ in de Bruijn notation and substitutions $s ::= \mathrm{id} \mid {\uparrow} \mid a \cdot s \mid s \circ t$. Its rules are the following:

- $\mathit{Beta}$: $(\lambda a) b \to a[b \cdot \mathrm{id}]$.
- $\mathit{App}$: $(ab)[s] \to a[s]\, b[s]$.
- $\mathit{Abs}$: $(\lambda a)[s] \to \lambda(a[\mathbf{1} \cdot (s \circ {\uparrow})])$.
- $\mathit{Clos}$: $a[s][t] \to a[s \circ t]$.
- $\mathit{Map}$: $(a \cdot s) \circ t \to a[t] \cdot (s \circ t)$.
- $\mathit{Ass}$: $(s_1 \circ s_2) \circ s_3 \to s_1 \circ (s_2 \circ s_3)$.
- $\mathit{VarId}$: $\mathbf{1}[\mathrm{id}] \to \mathbf{1}$.
- $\mathit{VarCons}$: $\mathbf{1}[a \cdot s] \to a$.
- $\mathit{IdL}$: $\mathrm{id} \circ s \to s$.
- $\mathit{ShiftId}$: ${\uparrow} \circ \mathrm{id} \to {\uparrow}$.
- $\mathit{ShiftCons}$: ${\uparrow} \circ (a \cdot s) \to s$.

Reduction is the compatible closure of these rules, inside terms and inside substitutions. Let

$$
M = \lambda v.\, (\lambda x.\, (\lambda y.\, y)((\lambda z.\, z)\, x))\, ((\lambda w.\, w)\, v),
$$

a closed pure λ-term typable in the simply typed λ-calculus, with de Bruijn form $\lambda((\lambda(\lambda\mathbf{1})((\lambda\mathbf{1})\mathbf{1}))((\lambda\mathbf{1})\mathbf{1}))$. Then $M$ has a λσ-reduction to its normal form $\lambda\mathbf{1}$ and also an infinite λσ-reduction sequence. The infinite sequence uses only $\mathit{Beta}$, $\mathit{App}$, $\mathit{Abs}$, $\mathit{Clos}$, $\mathit{Map}$ and $\mathit{Ass}$. Hence λσ does not preserve strong normalization: a strongly β-normalizing pure term need not be strongly λσ-normalizing.

## Expansion

Define $s_1 = (\lambda\mathbf{1})\mathbf{1} \cdot \mathrm{id}$, $\mathrm{rec}(t) = {\uparrow} \circ (\mathbf{1}[t] \cdot \mathrm{id})$ and $s_{n+1} = \mathrm{rec}(s_n)$, together with the contexts $C_x(y) = {\uparrow} \circ (\mathbf{1}[y] \cdot x)$ and $D_x(y) = \mathbf{1}[\mathbf{1}[x] \cdot y] \cdot x$. The proof rests on two lemmas.

- The duplication step: $s_1 \circ t \to^+ D_t(t \circ \mathrm{rec}(t))$.
- The capture step: $\mathrm{rec}(s) \circ t \to^+ C_t(s \circ t)$.

Writing $s_n \circ s_{n+1}$ as $n - 1$ applications of $\mathrm{rec}$ to $s_1$, composed with $s_{n+1}$, $n - 1$ capture steps and one duplication step give

$$
s_n \circ s_{n+1} \to^+ C_{s_{n+1}}^{\,n-1}(D_{s_{n+1}}(s_{n+1} \circ s_{n+2})).
$$

This produces an occurrence of $s_{n+1} \circ s_{n+2}$, and in particular $s_1 \circ s_1 \to^+ D_{s_1}(s_1 \circ s_2)$. Iterating along the growing family $(s_k \circ s_{k+1})_k$ gives an infinite reduction from $s_1 \circ s_1$. Finally $M \to^* \lambda(\mathbf{1}[s_1 \circ s_1])$ by two $\mathit{Beta}$ steps and one $\mathit{Clos}$ step, so $M$ inherits the infinite reduction. The infinite computation never reaches a normal form along this strategy, but $M$ still has a normal form reached by other strategies; the result is about strong, not weak, normalization. Pure β-reduction of $M$ terminates, by strong normalization of the simply typed λ-calculus.

Key unstated prerequisites needed before this node is ready for formalization:

- De Bruijn terms and the λσ-calculus with its complete rule set, including compatible reduction inside substitutions.
- The duplication and capture lemmas and the induction along $s_{k+1} = \mathrm{rec}(s_k)$.
- Simple typability of $M$ and strong normalization of the simply typed λ-calculus (for the contrast with β).

## Depends on

- [β-reduction](../beta-reduction-and-confluence/beta-reduction.md)
- [Simple types](../../simply-typed-lambda-calculus/ty.md)

## Proof depends on

- [Simple types](../../simply-typed-lambda-calculus/ty.md)

## Sources

- P.-A. Melliès, "Typed λ-calculi with explicit substitutions may not terminate", *Typed Lambda Calculi and Applications (TLCA 1995)*, Lecture Notes in Computer Science 902 (1995), 328–334, [https://doi.org/10.1007/bfb0014062](https://doi.org/10.1007/bfb0014062). The locators are: §1 (the λσ rules), §3.1 (the definition of $s_n$, $\mathrm{rec}$, $C$, $D$; Lemma 1, Duplication Step; Lemma 2, Capture Step; the Proposition and Corollary on $s_1 \circ s_1$), and §3.2 (the term $M$, its normalizing reduction, the Proposition $M \to^* \lambda(\mathbf{1}[s_1 \circ s_1])$ and the Theorem).
