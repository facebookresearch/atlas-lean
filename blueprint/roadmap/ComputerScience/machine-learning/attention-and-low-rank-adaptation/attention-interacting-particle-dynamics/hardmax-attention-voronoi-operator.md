# Zero-temperature hardmax attention and spherical Voronoi cells

In the zero-temperature limit $\beta \to +\infty$, softmax attention concentrates uniformly on the tokens maximizing the query-key inner product, partitioning the sphere into spherical Voronoi cells.

Let $d \ge 2$, $n \ge 2$, and let $Q, K, V \in \mathbb{R}^{d \times d}$. Given token positions $x = (x_1, \dots, x_n) \in (\mathbb{S}^{d-1})^n$, for each $i \in \{1, \dots, n\}$ define the **maximizing neighbor set**

$$
M_i(x) = \arg\max_{1 \le j \le n} \langle Q x_i, K x_j \rangle = \left\{j \in \{1, \dots, n\} : \langle Q x_i, K x_j \rangle = \max_{1 \le k \le n} \langle Q x_i, K x_k \rangle\right\}.
$$

Since $\{1, \dots, n\}$ is finite and nonempty, $1 \le |M_i(x)| \le n$. The **hardmax attention weights** are the pointwise $\beta \to +\infty$ limits of the softmax weights:

$$
A_{ij}^{\infty}(x) = \lim_{\beta \to +\infty} A_{ij}^{(\beta)}(x) = \begin{cases} |M_i(x)|^{-1}, & j \in M_i(x), \\ 0, & j \notin M_i(x). \end{cases}
$$

The associated **hardmax spherical vector field** is $F_i^{\infty}(x) = \mathbf{P}_{x_i^\perp}\!\left(\sum_{j \in M_i(x)} |M_i(x)|^{-1} V x_j\right)$. When $Q = K = I_d$, maximizing $\langle x, x_j \rangle$ over $j \in \{1, \dots, n\}$ for a fixed $x \in \mathbb{S}^{d-1}$ is equivalent to minimizing the Euclidean distance $\|x - x_j\|_2^2 = 2 - 2\langle x, x_j \rangle$, so the set of query directions attending to token $j$ is precisely the closed spherical Voronoi cell $\mathcal{V}_j(x) = \{z \in \mathbb{S}^{d-1} : \|z - x_j\|_2 \le \|z - x_k\|_2 \text{ for all } k\}$.

## Depends on

- [Continuous-time spherical self-attention ODE](continuous-time-self-attention-ode.md)
- [Nearest-site membership](../../../computational-geometry/voronoi-diagrams/mem-voronoi-nearest-sites-iff.md)

## Proof depends on

- [Continuous-time spherical self-attention ODE](continuous-time-self-attention-ode.md)
- [Nearest-site membership](../../../computational-geometry/voronoi-diagrams/mem-voronoi-nearest-sites-iff.md)

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 2.2 and Section 5. <https://doi.org/10.1090/bull/1863>
