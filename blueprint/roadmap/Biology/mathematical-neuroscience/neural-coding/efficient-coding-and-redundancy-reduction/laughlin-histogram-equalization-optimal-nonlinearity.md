# Laughlin histogram-equalization theorem for optimal noiseless neural coding

For a continuous scalar stimulus mapped noiselessly through a strictly increasing response nonlinearity into a bounded firing-rate range, the differential entropy of the output is uniquely maximized by the scaled cumulative distribution function of the stimulus.

**Theorem.** Let $S$ be a real-valued continuous random stimulus supported on an open interval $I \subseteq \mathbb{R}$ with continuous strictly positive probability density $p_S(s) > 0$ on $I$ and cumulative distribution function $F_S(s) = \int_{\inf I}^s p_S(u)\, du$. Fix a maximal output rate $R_{\max} > 0$, and let $g : I \to (0, R_{\max})$ be any $C^1$ strictly increasing bijection ($g'(s) > 0$ on $I$). Then the transformed response $Y = g(S)$ has density $p_Y(y) = p_S(g^{-1}(y)) / g'(g^{-1}(y))$ on $(0, R_{\max})$ and differential entropy satisfying

$$
h(Y) = -\int_0^{R_{\max}} p_Y(y) \ln p_Y(y)\, dy \le \ln R_{\max},
$$

with equality if and only if $g$ is the scaled cumulative distribution function (histogram equalization):

$$
g^*(s) = R_{\max}\, F_S(s) \qquad (s \in I),
$$

under which $Y = g^*(S)$ is uniformly distributed on $(0, R_{\max})$.

**Derivation.** Let $u(y) = 1 / R_{\max}$ be the uniform density on $(0, R_{\max})$. Then

$$
\ln R_{\max} - h(Y) = \int_0^{R_{\max}} p_Y(y) \ln\frac{p_Y(y)}{u(y)}\, dy = D_{\mathrm{KL}}(p_Y \,\|\, u) \ge 0,
$$

with equality if and only if $p_Y = u$ almost everywhere. Since $p_Y(g(s)) = p_S(s)/g'(s)$ is continuous on $I$, equality holds if and only if $g'(s) = R_{\max} p_S(s)$ for all $s \in I$; integrating from $\inf I$ with boundary condition $\lim_{s \to \inf I} g(s) = 0$ yields $g^*(s) = R_{\max} F_S(s)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Laughlin, "A simple coding procedure enhances a neuron's information capacity," *Zeitschrift für Naturforschung C* 36(9–10) (1981), 910–912. <https://doi.org/10.1515/znc-1981-9-1040>
- P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 4, §4.2. <https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/>
