# Abel–Jacobi height identity at zero admissible self-intersection

**Lemma (Ullmo, §2.1, Lemma 2.2, equation (5)).** Let $C$ be a smooth projective geometrically connected curve of genus $g\ge 2$ over a number field $K$. Write $\mathcal O_K$ for the ring of integers of $K$ and $\overline K$ for an algebraic closure. Suppose $C$ has a minimal regular semistable model over $\mathcal O_K$. Let $\omega_a$ be its relative dualizing sheaf with Zhang's admissible metrics, and suppose its admissible self-intersection $(\omega_a,\omega_a)_a$ is zero. Choose a degree-one divisor $D_0$ defined over $K$ with $(2g-2)[D_0]=[\omega_C]$ in $\operatorname{Pic}(C)$, where $\omega_C$ is the canonical sheaf of $C$. Let $j\colon C\to J_C$ be the Abel–Jacobi map $P\mapsto[P-D_0]$ to the Jacobian.

Write $h_{\mathrm{NT}}$ for the canonical Néron–Tate height associated with a symmetric theta divisor $\Theta$ on $J_C$, taken relative to $K$. The pairing of the [Faltings–Hriljac theorem](../neron-tate-heights-and-faltings-theory/faltings-hriljac-theorem.md) is normalized over $\mathbb Q$, so for $x\in J_C(K)$ this means $h_{\mathrm{NT}}(x)=\tfrac12[K:\mathbb Q]\,\langle x,x\rangle_{\mathrm{NT}}$. Write $h_{\omega_a}$ for the height associated with $\omega_a$, without dividing by $\deg\omega_C=2g-2$. Both heights are relative to $K$, that is, they are not divided by $[K:\mathbb Q]$. Separately, the degree defining a height at an algebraic point $Q$ is divided by $[K(Q):K]$, with $K(Q)$ its field of definition over $K$; this averages over the conjugates of $Q$ over $K$. For every $P\in C(\overline K)$,

$$
h_{\mathrm{NT}}(j(P))=\frac{g}{2g-2}\,h_{\omega_a}(P).
$$

## Depends on

- [Faltings–Hriljac theorem](../neron-tate-heights-and-faltings-theory/faltings-hriljac-theorem.md)

## Proof depends on

- [Faltings–Hriljac theorem](../neron-tate-heights-and-faltings-theory/faltings-hriljac-theorem.md)

## Sources

- Emmanuel Ullmo, *Positivité et discrétion des points algébriques des courbes*, Annals of Mathematics (2) 147 (1998), no. 1, 167–179, §2.1, Lemma 2.2, equation (5), <https://doi.org/10.2307/120987>.
