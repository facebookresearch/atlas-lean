# Degree of a fiber of a rational function

**Theorem.** Let $k$ be algebraically closed and $C$ a smooth projective integral curve over $k$. Let $f\in k(C)$ be nonconstant, viewed as a morphism $f:C\to\mathbb P^1_k$. Write $\deg f=[k(C):f^*k(\mathbb P^1_k)]$, where $f^*$ is pullback of rational functions. For every $Q\in\mathbb P^1(k)$ and every uniformizer $u_Q$ at $Q$,

$$
\sum_{\substack{R\in C(k)\\ f(R)=Q}} v_R(u_Q\circ f)=\deg f.
$$

The formula includes ramified fibers and the fiber over infinity. The multiplicity of a point in the fiber is the order of vanishing of the pulled-back uniformizer there.

## Depends on

- [Orders of vanishing and principal divisors](orders-of-vanishing-and-principal-divisors.md)

## Proof depends on

- [Orders of vanishing and principal divisors](orders-of-vanishing-and-principal-divisors.md)

## Expansion

The nonconstant morphism of projective curves is finite: it is proper and has finite fibers. Let $A=\mathcal O_{\mathbb P^1_k,Q}$ and let $B$ be the coordinate ring of the inverse image of $\operatorname{Spec} A$. The finite $A$-module $B$ is torsion-free because it embeds in $k(C)$. It is therefore free over the discrete valuation ring $A$, of rank $\deg f$ by passage to the fraction field. Thus $B/u_QB$ has dimension $\deg f$ over the residue field $k$ of $A$. The local factor of this quotient at each point $R$ over $Q$ is $\mathcal O_{C,R}/(u_Q\circ f)$. Its dimension over $k$ is $v_R(u_Q\circ f)$, by taking the successive quotients by powers of a uniformizer at $R$; each such quotient has dimension one because $R$ has residue field $k$. Summing the dimensions gives the formula.

## Sources

- A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 23, “Divisors and the Weil pairing,” MIT, Fall 2023, <https://math.mit.edu/classes/18.783/2023/LectureNotes23.pdf>, p. 3 (Theorem 23.6 and the definition of degree) and p. 4 (Theorem 23.9).
