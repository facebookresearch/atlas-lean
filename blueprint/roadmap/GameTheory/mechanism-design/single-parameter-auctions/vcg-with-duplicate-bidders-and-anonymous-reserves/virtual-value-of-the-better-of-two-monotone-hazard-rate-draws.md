# Virtual value of the better of two monotone-hazard-rate draws

Let $F$ have a density that is continuous and positive on $[a, b] \subseteq [0, \infty)$, a nondecreasing hazard rate on $[a, b)$ and virtual valuation $\varphi$, let $v_1, v_2$ be i.i.d. draws from $F$, and let $t \ge 0$ with $\Pr[\max\{v_1, v_2\} \ge t] > 0$. Then

$$\mathbb{E}\big[\max\{\varphi(v_1), \varphi(v_2)\} \,\big|\, \max\{v_1, v_2\} \ge t\big] \ge \tfrac13\, \mathbb{E}\big[\max\{v_1, v_2\} \,\big|\, \max\{v_1, v_2\} \ge t\big].$$

## Proof sketch

Write $v_{\max}, v_{\min}$, $\mu = \mathbb{E}[v] = \int_0^\infty (1 - F)$ and $H(x) = \int_0^x h$ (with $h = 0$ below $a$ and $e^{-H} = 1 - F = 0$ from $b$ on), which is nondecreasing and convex with $H(0) = 0$. Case $t = 0$: in a second-price auction between the two draws every winner pays at least $a$, so Myerson's lemma gives $\mathbb{E}[\max\{\varphi(v_1), \varphi(v_2)\}] = \mathbb{E}[v_{\min}]$. Convexity gives $H(2x) \ge 2H(x)$, so $\mathbb{E}[v_{\min}] = \int_0^\infty e^{-2H(x)}\,dx$ $\ge \int_0^\infty e^{-H(2x)}\,dx = \mu/2$. Superadditivity, $H(x) - H(m) \ge H(x - m)$ for $x \ge m$, gives $\mathbb{E}[v_{\max} \mid v_{\min} = m]$ $= m + \int_m^\infty e^{-(H(x) - H(m))}\,dx \le m + \mu$, so $\mathbb{E}[v_{\max}] \le \mathbb{E}[v_{\min}] + \mu$ $\le 3\,\mathbb{E}[v_{\min}]$. Since $\varphi$ is nondecreasing, $\max\{\varphi(v_1), \varphi(v_2)\} = v_{\max} - 1/h(v_{\max})$, so $\mathbb{E}[1/h(v_{\max})] \le \tfrac23 \mathbb{E}[v_{\max}]$. Case $t > 0$: conditioning on $v_{\max} \ge t$ does not decrease $\mathbb{E}[v_{\max}]$, and does not increase $\mathbb{E}[1/h(v_{\max})]$ because $1/h$ is nonincreasing; hence $\mathbb{E}[1/h(v_{\max}) \mid v_{\max} \ge t]$ $\le \tfrac23 \mathbb{E}[v_{\max}]$ $\le \tfrac23 \mathbb{E}[v_{\max} \mid v_{\max} \ge t]$.

## Depends on

- [Single-parameter environments and VCG with reserves](../vcg-with-monopoly-reserves/single-parameter-environments-and-vcg-with-reserves.md)

## Proof depends on

- [Myerson's lemma for single-parameter environments](../vcg-with-monopoly-reserves/myersons-lemma-for-single-parameter-environments.md)

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 4.1, Lemma 4.1, and Appendix A.
