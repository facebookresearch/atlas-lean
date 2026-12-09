# A signed square kernel on ordered supports

With $[N]=\{1,\ldots,N\}$, let $N\ge1$, $\beta=10^{-5}$, $H=N^{\beta/2}$, and $D=8d_0\le N^\beta$ with $d_0$ odd and squarefree. Let $F,J:[N]\to\mathbb C$ be bounded in modulus by one and supported in residue classes $a,b\pmod D$, respectively. Assume $b-a\equiv1\pmod 8$ and $b-a$ is a nonzero square modulo every prime dividing $d_0$. For **every** $x\in\operatorname{supp}F$ and $y\in\operatorname{supp}J$, require $x<y$ and $y-x\ne m^2$ for all integers $m\ge1$.

Write $e(t)=\exp(2\pi i t)$, $\widehat F(\xi)=N^{-1}\sum_{n=1}^N F(n)e(-n\xi)$, and similarly for $J$. For a reduced frequency $\xi\in\mathbb Q/\mathbb Z$ with denominator $q$, let $g(\xi)$ be the average of $e(\xi u^2)$ over units $u\pmod q$, with $q(0)=g(0)=1$. Then, with an absolute implied constant,

$$
\left|D\!\!\sum_{\substack{\xi\in\mathbb Q/\mathbb Z,\ q(\xi)\le H\\q(\xi)\ \mathrm{squarefree},\ \gcd(q(\xi),D)=1}} g(\xi)\widehat F(-\xi)\widehat J(\xi)\right|\ll H^{-1/3}.
$$

The ordering makes the model for positive shifts applicable in one direction; the signed kernel itself is supported on actual positive squares. In the application $F$ and $J$ restrict a single square-difference-free set to earlier and later intervals. Normalizing their coefficients by $D/|I_i|$ instead of $1/N$ changes the bound for the sum without the prefactor $D$ to $O(H^{-1/3}DN^2/(|I_1||I_2|))$.

This step follows the argument of a 2026 unrefereed preprint.

## Depends on

- Normalized finite Fourier coefficients and unit quadratic sums on rational frequencies.

## Proof depends on

- The uniform approximation to the Fourier transform of the signed square-shift measure in the proof of Proposition 6.1.

## Sources

- OpenAI, [“A power saving for square-difference-free sets”](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-power-saving-for-square-difference-free-sets-September-24-2026/paper.pdf#page=28), September 24, 2026, Proposition 6.1, (6.1)–(6.3) (p. 28), and Remark 6.2 (p. 35).
- [Ordered bilinear estimate and its root-residue multiplier](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/SelectedPair.lean#L60-L91), in the accompanying public formalization.
- [Interval-normalized form used for the selected pair](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/IntervalPair.lean#L20-L36), in the accompanying public formalization.
- [Uniform transform error](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/UniformRates.lean#L546-L558), in the accompanying public formalization.
