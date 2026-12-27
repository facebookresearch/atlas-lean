# Reference limits of the co-orientational order parameter

**Setting.** Let $P = \{\vec p_i\}$ and $Q = \{\vec q_i\}$ be two families of planar unit pseudo-vectors with angles $\alpha_i$ and $\beta_i$ at the same $n \ge 1$ sites, with orientational order parameters $\mathrm{OOP}_P$, $\mathrm{OOP}_Q$ and co-orientational order parameter $\mathrm{COOP}_{PQ}$, as in [Orientational and co-orientational order parameters of planar fibers](orientational-and-co-orientational-order.md). Brackets denote the uniform average over the sites. Two angle families $a$ and $b$ are independent as orientations if, for all $\pi$-periodic functions $f,g : \mathbb R \to \mathbb R$,

$$\langle f(a_i)g(b_i)\rangle = \langle f(a_i)\rangle\,\langle g(b_i)\rangle.$$

**Uncorrelated limit.** Suppose $\alpha$ and $\beta$ are independent in this sense. Assume both directors lie along $(1,0)$: for $(K,\varphi)=(P,\alpha)$ and $(Q,\beta)$, $\langle \cos 2\varphi_i\rangle = \mathrm{OOP}_K$ and $\langle \sin 2\varphi_i\rangle = 0$. Then

$$\mathrm{COOP}_{PQ} = \mathrm{COOP}_u = \big\langle 2(p_{i,x} q_{i,x} + p_{i,y} q_{i,y})^2 - 1 \big\rangle = \langle 2p_{i,x}^2 - 1\rangle\,\langle 2 q_{i,x}^2 - 1\rangle = \mathrm{OOP}_P \cdot \mathrm{OOP}_Q .$$

**Noisy-correlated limit.** Suppose $\mathrm{OOP}_P > 0$ and the noise angles $\alpha_i-\beta_i$ are independent of $\alpha_i$ in the same sense, with no assumption on the directors. Then $Q$ is no more ordered than $P$, that is, $\mathrm{OOP}_Q \le \mathrm{OOP}_P$, and

$$\mathrm{COOP}_{PQ} = \mathrm{COOP}_c = \frac{\min(\mathrm{OOP}_P, \mathrm{OOP}_Q)}{\max(\mathrm{OOP}_P, \mathrm{OOP}_Q)} .$$

**These are reference values, not extrema.** At two sites, let $P$, $Q$ and $R$ have angle pairs $(\pi/12,-\pi/12)$, $(\pi/6,-\pi/6)$ and $(-\pi/6,\pi/6)$, respectively. Then

$$\mathrm{COOP}_{PR} = 0 < \mathrm{OOP}_P\,\mathrm{OOP}_R = \frac{\sqrt{3}}{4}$$

and

$$\mathrm{COOP}_{PQ} = \frac{\sqrt{3}}{2} > \frac{\min(\mathrm{OOP}_P,\mathrm{OOP}_Q)}{\max(\mathrm{OOP}_P,\mathrm{OOP}_Q)} = \frac{1}{\sqrt{3}}.$$

## Remarks

The source's claims beyond the statement above.

Drew et al., Theorems 5 and 7 (not read; unverified), describe two constructions. The anti-correlated example combines two different correlations in a two-fiber family and gives $\mathrm{COOP} < \mathrm{COOP}_u$. The ultra-correlated example pairs the angles in decreasing order and gives $\mathrm{COOP} > \mathrm{COOP}_c$.

For two families with random biological variability, $\mathrm{COOP}_u$ and $\mathrm{COOP}_c$ bracket the observed value and calibrate how strongly the families' orientations are coupled.

## Sources

- N. K. Drew, M. A. Eagleson, D. B. Baldo, K. K. Parker, A. Grosberg, "Metrics for assessing cytoskeletal orientational correlations and consistency", *PLoS Computational Biology* 11(4) (2015) e1004190. Theorem 4 (uncorrelated COOP, Eqs. (20)–(22)), Theorem 5 (anti-correlated COOP), Theorem 6 (correlated COOP, Eqs. (28)–(30)), Theorem 7 (ultra-correlated COOP). <https://doi.org/10.1371/journal.pcbi.1004190>. PMCID: PMC4388480.
