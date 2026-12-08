# Under a monotone hazard rate the monopoly price plus the virtual value exceeds the value

Let $F$ have a density that is continuous and positive on $[a, b] \subseteq [0, \infty)$ and a nondecreasing hazard rate $h$ on $[a, b)$, with virtual valuation $\varphi$ and [monopoly price](single-parameter-environments-and-vcg-with-reserves.md) $r$. Then $r + \varphi(v) \ge v$ for every $v \in [r, b)$.

## Proof sketch

Since $\varphi$ is continuous on $[a, b]$ with $\varphi(b) = b \ge 0$, the infimum $r$ satisfies $\varphi(r) \ge 0$, so $1/h(r) \le r$ when $r < b$. For $v \in [r, b)$, monotonicity gives $1/h(v) \le 1/h(r) \le r$, hence $r + \varphi(v) = r + v - 1/h(v) \ge v$.

## Depends on

- [Single-parameter environments and VCG with reserves](single-parameter-environments-and-vcg-with-reserves.md)

## Proof depends on

None.

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 3.1, Lemma 3.1.
