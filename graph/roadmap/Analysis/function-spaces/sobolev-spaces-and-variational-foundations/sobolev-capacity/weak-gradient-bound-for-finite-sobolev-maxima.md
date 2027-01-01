# Weak gradient bound for finite Sobolev maxima

**Lemma (Kinnunen, §4.1, proof of Theorem 4.4, p. 94).** Let $n\ge 1$ and $k\ge 1$ be integers, let $1<p<\infty$, and let $u_1,\ldots,u_k$ be real-valued functions in $W^{1,p}(\mathbb R^n)$. Their pointwise maximum $v_k=\max_{1\le i\le k}u_i$ belongs to $W^{1,p}(\mathbb R^n)$, and

$$
|Dv_k|\le \max_{1\le i\le k}|Du_i|\qquad\text{almost everywhere in }\mathbb R^n,
$$

where $D$ denotes the weak gradient and $|\cdot|$ is the Euclidean norm on $\mathbb R^n$.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): the inputs and their maximum belong to the first-order Sobolev space.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): the asserted gradient inequality holds outside a set of Lebesgue measure zero.

## Proof

Start with $v_1=u_1$. For $2\le j\le k$, set $v_j=\max\{v_{j-1},u_j\}$. Kinnunen’s binary maximum rule (§2.2, Remarks 2.4(3), p. 31) gives $v_j\in W^{1,p}(\mathbb R^n)$ whenever $v_{j-1}\in W^{1,p}(\mathbb R^n)$, and gives the formula

$$
Dv_j=\begin{cases}
Dv_{j-1}, & v_{j-1}\ge u_j,\\
Du_j, & v_{j-1}<u_j
\end{cases}
\qquad\text{almost everywhere in }\mathbb R^n.
$$

The two input gradients agree almost everywhere on $\{v_{j-1}=u_j\}$, so the choice of branch there does not affect the formula. Outside the union of the finitely many exceptional null sets, each step gives $|Dv_j|\le\max\{|Dv_{j-1}|,|Du_j|\}$. Iterating from $v_1=u_1$ gives the stated bound.

## Expansion

Attach the binary Sobolev maximum rule from §2.2, Remarks 2.4(3), p. 31, including closure under the maximum and agreement of the input weak gradients almost everywhere on the equality set.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf), Department of Mathematics, Aalto University, 2026, §2.2, Remarks 2.4(3), p. 31 (binary maximum rule and agreement on ties); §4.1, proof of Theorem 4.4, p. 94 (finite maximum gradient bound).
