# Derivative of a cutoff integral

Let $\sigma > 1$, and for a pair of countries let the following be given:
- a density $g \ge 0$ of blueprints $(\alpha, \phi)$ on $(0, \infty)^2$;
- a function $\bar\alpha\colon(0, \infty) \to (0, \infty)$;
- techniques $t(\alpha, \phi, a) \ge 0$ (in the source, the optimal techniques (A17) at cutoff $a$).

Put $\psi(a, \alpha, \phi) = t(\alpha, \phi, a)\,\alpha^{1-\sigma}g(\alpha, \phi)$ for $\alpha > 0$ and $\psi(a, \alpha, \phi) = 0$ for $\alpha \le 0$. For $a > 0$, let

$$J(a, \phi) = \int_0^{a\bar\alpha(\phi)}\psi(a, \alpha, \phi)\,d\alpha, \qquad I(a) = \int_0^\infty J(a, \phi)\,d\phi,$$

so that, in the source's notation, $(w\tau\sigma/(\sigma - 1))^{1-\sigma}I(\alpha^*)$ is the cutoff integral $\iint c^{1-\sigma}g$ of (A22) and (A23). Also put

$$K(a, \phi) = \int_0^{a\bar\alpha(\phi)}\partial_a\psi(a, \alpha, \phi)\,d\alpha + \bar\alpha(\phi)\,\psi(a, a\bar\alpha(\phi), \phi).$$

*Labeled hypotheses* on an open interval $V \subseteq (0, \infty)$:
- **(C1)** For every $\phi > 0$ and $a \in V$, $\psi(a, \cdot, \phi)$ is almost everywhere strongly measurable and integrable on $(0, \infty)$.
- **(C2)** For every $\phi > 0$ there is $h_\phi$, integrable on $(0, \infty)$, such that for almost every $\alpha > 0$ and every $a \in V$ the derivative $\partial_a\psi(a, \alpha, \phi)$ exists with $|\partial_a\psi(a, \alpha, \phi)| \le h_\phi(\alpha)$. Moreover, $\partial_a\psi(a, \cdot, \phi)$ is almost everywhere strongly measurable and integrable on $(0, \infty)$ for $a \in V$.
- **(C3) at $a_1 \in V$.** For every $\phi > 0$, $\psi(\cdot, \cdot, \phi)$ is continuous at $(a_1, a_1\bar\alpha(\phi))$.
- **(C4) at $a_0 \in V$.**
    - $\phi \mapsto J(a, \phi)$ is almost everywhere strongly measurable for $a \in V$, and integrable on $(0, \infty)$ for $a = a_0$.
    - $\phi \mapsto K(a_0, \phi)$ is almost everywhere strongly measurable.
    - There is $b$, integrable on $(0, \infty)$, with $|K(a, \phi)| \le b(\phi)$ for every $a \in V$ and almost every $\phi$.

**Theorem.**

1. Under (C1)–(C2), and (C3) at $a_1$: for every $\phi > 0$, $a \mapsto J(a, \phi)$ is differentiable at $a_1$ with derivative $K(a_1, \phi)$.
2. Under (C1)–(C2), (C3) at every $a \in V$, and (C4) at $a_0$: $I$ is differentiable at $a_0$ with $I'(a_0) = \int_0^\infty K(a_0, \phi)\,d\phi$.
3. *(One technique, no fixed-cost heterogeneity.)* Let $g_1 \ge 0$ on $(0, \infty)$ with $\alpha \mapsto \alpha^{1-\sigma}g_1(\alpha)$ integrable on $(0, \infty)$, and let $I_1(a) = \int_0^a\alpha^{1-\sigma}g_1(\alpha)\,d\alpha$. If $g_1$ is continuous at $a_0 > 0$, then $I_1'(a_0) = a_0^{1-\sigma}g_1(a_0)$. If moreover $I_1(a_0) > 0$, then $\gamma = d\ln I_1/d\ln a$ at $a_0$ equals $a_0^{2-\sigma}g_1(a_0)/I_1(a_0)$.

**Proof.**

(1) Fix $\phi$ and write $x(a) = a\bar\alpha(\phi)$.
- For $a \in V$, (C1) and [splitting an integral over a half-line](../../../Analysis/real-functions/integration/splitting-an-integral-over-a-half-line.md), applied to Lebesgue measure, give $J(a, \phi) = A(a) - \Phi(a)$, with $A(a) = \int_{(0, \infty)}\psi(a, \alpha, \phi)\,d\alpha$ and $\Phi(a) = \int_{(x(a), \infty)}\psi(a, \alpha, \phi)\,d\alpha$.
- By the [parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md), applied with Lebesgue measure on $(0, \infty)$, the bound $h_\phi$ and the neighborhood $V$ of $a_1$ (hypotheses (C1)–(C2)), $A'(a_1) = \int_{(0, \infty)}\partial_a\psi(a_1, \alpha, \phi)\,d\alpha$.
- By the [derivative of an integral with a moving lower limit](../../../Analysis/real-functions/integration/derivative-of-an-integral-with-a-moving-lower-limit.md), applied with $E = \mathbb R$, $U = (0, \infty)$, $\theta_0 = a_1$, the lower limit $x$ (whose derivative is $\bar\alpha(\phi)$), $c = 0 < x(a_1)$, the neighborhood $V$ and $h = h_\phi$, its hypotheses 1–3 are (C1), (C2) and (C3) at $a_1$. So $\Phi'(a_1) = \int_{(x(a_1), \infty)}\partial_a\psi(a_1, \alpha, \phi)\,d\alpha - \psi(a_1, x(a_1), \phi)\,\bar\alpha(\phi)$.
- Subtract. Splitting $\int_{(0, \infty)}\partial_a\psi(a_1, \cdot, \phi)$ at $x(a_1)$ in the same way (integrable by (C2)) gives $K(a_1, \phi)$.

(2) By part 1, for almost every $\phi$ and every $a \in V$, $a \mapsto J(a, \phi)$ has derivative $K(a, \phi)$ at $a$, with $|K(a, \phi)| \le b(\phi)$. Apply the [parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md) in $\phi$, with Lebesgue measure on $(0, \infty)$ and the hypotheses (C4).

(3) Take $\psi(a, \alpha) = \alpha^{1-\sigma}g_1(\alpha)$ for $\alpha > 0$ (and $0$ for $\alpha \le 0$), independent of $a$, with $\bar\alpha = 1$ and a single $\phi$.
- (C1) is the integrability hypothesis.
- (C2) holds with $\partial_a\psi = 0$ and $h = 0$.
- (C3) at $a_0$ holds because $\alpha^{1-\sigma}$ is continuous at $a_0$ and $g_1$ is.

The computation in part 1 gives $I_1'(a_0) = 0 + \psi(a_0, a_0) = a_0^{1-\sigma}g_1(a_0)$, and $\gamma = a_0I_1'(a_0)/I_1(a_0)$.

## Depends on

No page: the statement is self-contained.

## Proof depends on

- [Derivative of an integral with a moving lower limit](../../../Analysis/real-functions/integration/derivative-of-an-integral-with-a-moving-lower-limit.md)
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Splitting an integral over a half-line](../../../Analysis/real-functions/integration/splitting-an-integral-over-a-half-line.md)

## Sources

- C. Arkolakis, A. Costinot and A. Rodríguez-Clare, "New trade models, same old gains?", *American Economic Review* 102(1):94–130, 2012, <https://doi.org/10.1257/aer.102.1.94>:
  - Appendix B, (A17)–(A23) and the differentiation in (A33)–(A35), pp. 123–126 (the elasticities $\gamma_{ij}$ of the cutoff integrals);
  - Section III.B, (21), p. 111 ("$\gamma_{ij} \equiv d\ln[\int_0^{\alpha^*_{ij}}\alpha^{1-\sigma}g_i(\alpha)\,d\alpha]/d\ln\alpha^*_{ij}$").

  The page states the domination, measurability and continuity conditions (C1)–(C4) for these integrands as labeled hypotheses. The cutoff is an upper limit in $\alpha$; the page writes the integral up to the cutoff as the integral over $(0, \infty)$ minus the integral beyond the cutoff, whose moving lower limit the linked result covers. The integral in $\phi$ is the outer integral of (A22), differentiated under the integral sign by the hypotheses (C4). Read in the published version.
