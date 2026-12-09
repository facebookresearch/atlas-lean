# Zero-temperature hardmax freezes every spherical configuration

At $\beta = +\infty$, identity-value spherical hardmax freezes every configuration on $(\mathbb{S}^{d-1})^n$.

Let $d \ge 2$ and $n \ge 2$, and consider the zero-temperature hardmax operator $F^\infty$ on $(\mathbb{S}^{d-1})^n$. For $Q = K = V = I_d$ on $(\mathbb{S}^{d-1})^n$, every pairwise-distinct configuration $x = (x_1, \dots, x_n)$ satisfies $\langle x_i, x_i \rangle = 1 > \langle x_i, x_j \rangle$ for all $j \ne i$, so $M_i(x) = \{i\}$ and $F_i^\infty(x) = \mathbf{P}_{x_i^\perp}(x_i) = 0$. Even with duplicate tokens ($M_i(x) = \{j : x_j = x_i\}$), their average equals $x_i$, so every configuration in $(\mathbb{S}^{d-1})^n$ is a fixed point of $F^\infty$.

## Depends on

- [Zero-temperature hardmax attention and spherical Voronoi cells](hardmax-attention-voronoi-operator.md)

## Proof depends on

- [Zero-temperature hardmax attention and spherical Voronoi cells](hardmax-attention-voronoi-operator.md)

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 4 (zero-temperature freezing). <https://doi.org/10.1090/bull/1863>
