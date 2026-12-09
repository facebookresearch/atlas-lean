# Curvature two-form and Cartan's second structure equation

The curvature $\Omega = D\omega$ of a principal connection $\omega$ is a horizontal $\operatorname{Ad}$-equivariant $\mathfrak{g}$-valued $2$-form given by Cartan's structure equation $\Omega = d\omega + \frac{1}{2}[\omega \wedge \omega]$.

Let $\pi : P \to M$ be a smooth principal $G$-bundle with connection $1$-form $\omega \in \Omega^1(P; \mathfrak{g})$ and horizontal projection $X \mapsto X^H$ onto $H_p = \ker(\omega_p)$. For any $\mathfrak{g}$-valued $k$-form $\eta \in \Omega^k(P; \mathfrak{g})$, its exterior covariant derivative is $(D\eta)(X_0, \dots, X_k) = (d\eta)(X_0^H, \dots, X_k^H)$. For $\mathfrak{g}$-valued forms $\alpha \in \Omega^p(P; \mathfrak{g})$ and $\beta \in \Omega^q(P; \mathfrak{g})$, define the graded bracket $[\alpha \wedge \beta] \in \Omega^{p+q}(P; \mathfrak{g})$ using the convention

$$
[\omega \wedge \omega](X, Y) = [\omega(X), \omega(Y)] - [\omega(Y), \omega(X)] = 2[\omega(X), \omega(Y)].
$$

The **curvature $2$-form** of $\omega$ is $\Omega = D\omega \in \Omega^2(P; \mathfrak{g})$.

**Theorem (Cartan's second structure equation).** The curvature $2$-form $\Omega = D\omega$ is horizontal ($\iota_{A^\#} \Omega = 0$ for all $A \in \mathfrak{g}$) and $\operatorname{Ad}$-equivariant ($(R_g)^* \Omega = \operatorname{Ad}_{g^{-1}} \circ \Omega$), and satisfies

$$
\Omega = d\omega + \frac{1}{2}[\omega \wedge \omega],
$$

that is, $\Omega(X, Y) = d\omega(X, Y) + [\omega(X), \omega(Y)]$ for all smooth vector fields $X, Y \in \mathfrak{X}(P)$.

In a local section $s : U \to P$ with gauge potential $A = s^* \omega \in \Omega^1(U; \mathfrak{g})$, the local field strength $F_A = s^* \Omega \in \Omega^2(U; \mathfrak{g})$ satisfies $F_A = dA + \frac{1}{2}[A \wedge A]$, with coordinate components $F_{\mu\nu} = \partial_\mu A_\nu - \partial_\nu A_\mu + [A_\mu, A_\nu]$. Moreover, $\Omega = 0$ if and only if the horizontal distribution $H = \ker(\omega)$ is Frobenius integrable. (Authors such as Kobayashi–Nomizu who include a factor $\frac{1}{2}$ in the exterior derivative write $d\omega(X, Y) = -\frac{1}{2}[\omega(X), \omega(Y)] + \Omega(X, Y)$.)

## Depends on

- [Principal bundles and Ehresmann connections](principal-bundle-and-ehresmann-connection.md)

## Proof depends on

- [Principal bundles and Ehresmann connections](principal-bundle-and-ehresmann-connection.md)
- [Exterior derivative of a one-form](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/weinstein-conjecture/is-exterior-derivative.md)

## Sources

- M. J. D. Hamilton, *Mathematical Gauge Theory: With Applications to the Standard Model of Particle Physics*, Universitext, Springer, 2017. https://doi.org/10.1007/978-3-319-68439-0, Chapter 5, §5.5, Theorem 5.5.4 (global Cartan structure equation) and §5.6, Proposition 5.6.2 (local structure equation).
- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience / Wiley, 1963 (ISBN 978-0-471-15733-5), Chapter II, §5, Theorem 5.2 (structure equation, with Kobayashi–Nomizu exterior-derivative normalization).
- D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981 (Dover reprint 2005, ISBN 978-0-486-44546-5), Chapter 2 (curvature $2$-form and structure equation).
