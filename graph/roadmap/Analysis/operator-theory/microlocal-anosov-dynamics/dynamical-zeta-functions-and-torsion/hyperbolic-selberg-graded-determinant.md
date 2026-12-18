# Graded determinant of a twisted hyperbolic Selberg factor

Use the [Selberg factors](hyperbolic-selberg-factors.md) for $Y=\Gamma\backslash G/K$,
$G=\mathrm{SO}_0(2m+1,1)$, $m\ge1$, and unitary $\rho$. Suppose the orthogonal
$M$-representation $\eta$ lifts to a virtual real $K$-representation
$\widehat\eta=\tau_+-\tau_-$, meaning that restriction gives $\eta$ in the representation
ring of $M$. Assume the Casimir of $\mathfrak m=\operatorname{Lie}(M)$ acts on $\eta$
by a scalar $C_{\mathfrak m,\eta}$.

Use the Casimir $C_{\mathfrak g}=-\sum_i e_i^2+\sum_j f_j^2$, with $e_i$ and $f_j$
orthonormal for $B$ on $\mathfrak p$ and $-B$ on $\mathfrak k$, respectively.
Write $C_{\mathfrak k}=\sum_j f_j^2$ and use the same convention on $\mathfrak m$.
Put

$$
c_{\mathfrak g}=-\tfrac18\operatorname{tr}_{\mathfrak p}C_{\mathfrak k}
-\tfrac1{24}\operatorname{tr}_{\mathfrak k}C_{\mathfrak k},\qquad
c_{\mathfrak m}=-\tfrac1{24}\operatorname{tr}_{\mathfrak m}C_{\mathfrak m},
$$

with traces in the adjoint actions. Let $A_\pm$ be $C_{\mathfrak g}$ acting on sections
of the homogeneous bundles of $\tau_\pm$ on $Y$ twisted by the flat bundle of $\rho$.
For $u(s)=s^2-c_{\mathfrak g}+c_{\mathfrak m}-C_{\mathfrak m,\eta}$, the factor is
holomorphic on a right half-plane and continues meromorphically to $\mathbb C$.
For some odd polynomial $P$ it satisfies

$$
Z_{\eta,\rho}(s)=e^{P(s)}\frac{\det_\zeta(u(s)+A_+)}{\det_\zeta(u(s)+A_-)}.
$$

Here the determinants are zeta regularized, initially for large positive real $s$,
with the quotient interpreted meromorphically.

## Depends on

- [Twisted Selberg factors in odd hyperbolic dimension](hyperbolic-selberg-factors.md)
- [Ray–Singer torsion](ray-singer-analytic-torsion.md)

## Expansion

Separate the heat trace formula for the two homogeneous bundles, the identity and
nonidentity orbital integrals, and the Mellin transform of their difference. Retain
the polynomial from the identity contribution. For exterior powers, identify the
virtual lift in (5.91) and the spectral shift in (5.100).

## Sources

- S. Shen, [*Analytic Torsion and Dynamical Flow: A Survey on the Fried Conjecture*](https://webusers.imj-prg.fr/~shu.shen/publication/SurveyFried.pdf), Progress in Mathematics 338 (2021), §5.5, (5.49)–(5.52) and (5.75), and §5.7, Proposition 5.22, (5.92)–(5.96), pp. 276, 279 and 282–283.
