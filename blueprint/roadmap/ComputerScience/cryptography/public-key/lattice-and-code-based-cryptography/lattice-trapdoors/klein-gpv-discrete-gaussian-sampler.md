# Klein–GPV discrete Gaussian lattice sampler (SampleD)

Given any basis $B$ of a full-rank lattice $\Lambda \subset \mathbb{R}^n$, center $c$, and width $s \ge \|\widetilde{B}\| \cdot \omega(\sqrt{\log n})$, the randomized nearest-plane algorithm $\mathsf{SampleD}$ outputs a sample statistically close to the discrete Gaussian $D_{\Lambda, s, c}$.

Let $\Lambda = \mathcal{L}(B) \subset \mathbb{R}^n$ be a full-rank lattice with ordered basis $B = (b_1, \dots, b_n)$ and Gram–Schmidt orthogonalization $\widetilde{B} = (\widetilde{b}_1, \dots, \widetilde{b}_n)$, where $\|\widetilde{B}\| = \max_{1 \le i \le n} \|\widetilde{b}_i\|_2 > 0$. Given a center $c \in \mathbb{R}^n$ and width $s > 0$, the algorithm $\mathsf{SampleD}(B, s, c)$ sets $v_n = 0$ and $c_n = c$, and for $i = n, n - 1, \dots, 1$ computes

$$
c_i' = \frac{\langle c_i, \widetilde{b}_i \rangle}{\|\widetilde{b}_i\|_2^2}, \qquad s_i' = \frac{s}{\|\widetilde{b}_i\|_2},
$$

samples an integer $z_i \leftarrow D_{\mathbb{Z}, s_i', c_i'}$, and updates $c_{i-1} = c_i - z_i b_i$ and $v_{i-1} = v_i + z_i b_i$, outputting $v_0 \in \Lambda$.

**Theorem (Gentry–Peikert–Vaikuntanathan).** For any $\varepsilon \in (0, 1/2)$, if $s \ge \|\widetilde{B}\| \cdot \eta_\varepsilon(\mathbb{Z})$ (in particular, if $s \ge \|\widetilde{B}\| \cdot \omega(\sqrt{\log n})$ for negligible $\varepsilon = n^{-\omega(1)}$), then the output distribution of $\mathsf{SampleD}(B, s, c)$ has statistical distance at most

$$
\Delta\bigl(\mathsf{SampleD}(B, s, c),\, D_{\Lambda, s, c}\bigr) \le \left(\frac{1 + \varepsilon}{1 - \varepsilon}\right)^n - 1
$$

(negligible when $\varepsilon = n^{-\omega(1)}$).

## Proof sketch

Factor the Gaussian weight $\rho_{s, c}(v) = \prod_{i=1}^n \rho_{s_i', c_i'}(z_i)$ orthogonally along the Gram–Schmidt subspaces $\widetilde{b}_n, \dots, \widetilde{b}_1$. At each step $i$, because $s_i' = s / \|\widetilde{b}_i\|_2 \ge \eta_\varepsilon(\mathbb{Z})$, the normalizing mass $\rho_{s_i', c_i'}(\mathbb{Z})$ lies within relative factor $(1 - \varepsilon)/(1 + \varepsilon)$ of $\rho_{s_i'}(\mathbb{Z})$ independently of the shifted center $c_i'$. Multiplying these $n$ relative bounds shows that every lattice point $v \in \Lambda$ receives probability within a factor $((1 + \varepsilon)/(1 - \varepsilon))^n$ of $D_{\Lambda, s, c}(v)$.

## Expansion

Derived here, not stated in the cited sources: the bound is at most $3 n \varepsilon$ whenever $n \varepsilon \le 1/4$.

## Depends on

- [Gaussian function, Gaussian mass and discrete Gaussian on a lattice](../lattice-gaussians-and-smoothing-parameter/discrete-gaussian-on-a-lattice.md)
- [Smoothing parameter of a lattice](../lattice-gaussians-and-smoothing-parameter/smoothing-parameter.md)

## Proof depends on

- [Gaussian function, Gaussian mass and discrete Gaussian on a lattice](../lattice-gaussians-and-smoothing-parameter/discrete-gaussian-on-a-lattice.md)
- [Smoothing parameter of a lattice](../lattice-gaussians-and-smoothing-parameter/smoothing-parameter.md)
- [A Gaussian reduced modulo a lattice is close to uniform](../lattice-gaussians-and-smoothing-parameter/gaussian-modulo-lattice-is-close-to-uniform.md)

## Sources

- C. Gentry, C. Peikert, and V. Vaikuntanathan, "Trapdoors for Hard Lattices and New Cryptographic Constructions", *STOC 2008*, Theorem 4.1 ([DOI 10.1145/1374376.1374407](https://doi.org/10.1145/1374376.1374407)).
- C. Peikert, "A Decade of Lattice Cryptography", *Foundations and Trends in Theoretical Computer Science* 10(4), 2016, Section 2.4 ([DOI 10.1561/0400000074](https://doi.org/10.1561/0400000074)).
