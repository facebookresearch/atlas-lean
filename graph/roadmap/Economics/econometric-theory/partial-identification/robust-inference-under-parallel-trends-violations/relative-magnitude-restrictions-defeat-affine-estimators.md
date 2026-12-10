# Under relative-magnitude restrictions every affine estimator has infinite worst-case bias

**Theorem.** Let $\underline T, \bar T \ge 1$, let the target be the first post-treatment effect, $\theta = \tau_1$ (so $l = e_1$), and let $\Delta = \Delta^{\mathrm{RM}}(\bar M)$ be a [relative-magnitude restriction](../parallel-trends-violations/trend-restriction-classes.md) with $\bar M > 0$. Then every affine estimator has [worst-case bias](affine-estimator-worst-case-bias.md) $\bar b(a, v) = \infty$.

**Proof.** Write $v = (v_{\mathrm{pre}}, v_{\mathrm{post}})$. The zero vector lies in $\Delta^{\mathrm{RM}}(\bar M)$. If $v_{\mathrm{post}} \ne e_1$, take $\delta = 0$ and $\tau_{\mathrm{post}} = c(v_{\mathrm{post}} - e_1)$ with $c > 0$: the quantity in (17) is $|a + c\,\|v_{\mathrm{post}} - e_1\|^2|$, which tends to infinity with $c$.

If $v_{\mathrm{post}} = e_1$, the terms in $\tau_{\mathrm{post}}$ cancel and the quantity in (17) is $|a + v^{\top}\delta|$. For $\sigma \in \{1, -1\}$ let $\delta^{\sigma}$ have $\delta^{\sigma}_{-1} = 1$, $\delta^{\sigma}_s = 0$ for $s \le -2$, and $\delta^{\sigma}_t = \sigma\bar M$ for all $t \ge 1$. With $\delta_0 = 0$, the pre-treatment changes $|\delta^{\sigma}_{s+1} - \delta^{\sigma}_s|$ are at most $1$, with the value $1$ at $s = -1$, so their maximum is $1$; the post-treatment changes are $|\delta^{\sigma}_1 - \delta^{\sigma}_0| = \bar M$ and $0$ afterwards. So $\delta^{\sigma} \in \Delta^{\mathrm{RM}}(\bar M)$, and so is $c\,\delta^{\sigma}$ for every $c > 0$, because both sides of the defining inequalities scale by $c$. Here $v^{\top}\delta^{\sigma} = v_{-1} + \sigma\bar M$. Since $\bar M > 0$, the numbers $v_{-1} + \bar M$ and $v_{-1} - \bar M$ are not both zero; choosing $\sigma$ with $v_{-1} + \sigma\bar M \ne 0$, the quantity $|a + c(v_{-1} + \sigma\bar M)|$ at $\delta = c\,\delta^{\sigma}$ tends to infinity with $c$.

## Depends on

- [Worst-case bias of an affine estimator under a trend restriction](affine-estimator-worst-case-bias.md)
- [Relative-magnitude, smoothness and sign restrictions on differential trends](../parallel-trends-violations/trend-restriction-classes.md)

## Proof depends on

No page prerequisites beyond those under Depends on: the proof above is complete and uses only the definitions.

## Sources

- A. Rambachan and J. Roth, "A more credible approach to parallel trends", *Review of Economic Studies* 90(5):2555–2591, 2023, <https://doi.org/10.1093/restud/rdad018>: Section 4.3.2 (the example $\Delta^{\mathrm{RM}}(\bar M)$), which states the conclusion with a one-line reason; the proof on this page is written out from that reason.
