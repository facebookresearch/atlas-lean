# Two bidders where monopoly reserves earn half

Let bidder $1$ have value $1$ and bidder $2$ a value with distribution $F_2(z) = 1 - 1/z$ on $[1, H)$ and an atom of mass $1/H$ at $H > 1$, so that every price in $[1, H]$ earns expected revenue $1$ from bidder $2$ alone and $1$ is a monopoly price. Then the single-item VCG mechanism with reserve $1$ for both bidders earns revenue $1$ at every profile, while the truthful mechanism that offers bidder $2$ the price $H$ and otherwise sells to bidder $1$ at price $1$ earns $2 - 1/H$ in expectation. The ratio $2 - 1/H$ of the two revenues tends to $2$ as $H \to \infty$; the source presents this example, as a sketch, as a matching lower bound for the [matroid bound](vcg-with-monopoly-reserves-2-approximates-the-optimal-revenue-in-matroid-environments.md).

## Proof sketch

Both bidders meet the reserve. Bidder $2$ wins when $v_2 > 1$ and pays $\max\{1, v_1\} = 1$; otherwise the tie-breaking winner pays $1$. The posted-price mechanism earns $H \cdot \Pr[v_2 = H] + 1 \cdot \Pr[v_2 < H] = 1 + (1 - 1/H)$. The source notes that the distribution can be perturbed so that the monopoly price $1$ is uniquely optimal; that step is not part of this page.

## Depends on

- [VCG with monopoly reserves 2-approximates the optimal revenue in matroid environments](vcg-with-monopoly-reserves-2-approximates-the-optimal-revenue-in-matroid-environments.md)
- [Single-parameter environments and VCG with reserves](single-parameter-environments-and-vcg-with-reserves.md)

## Proof depends on

None.

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 3.2, Example 3.11.
