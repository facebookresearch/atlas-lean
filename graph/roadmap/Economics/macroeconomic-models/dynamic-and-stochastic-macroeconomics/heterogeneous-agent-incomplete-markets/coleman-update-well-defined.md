# The pointwise Coleman update is well defined

In the no-borrowing income-fluctuation problem, let $\beta\in(0,1)$, $r>-1$, $w>0$, and $\beta(1+r)<1$. Let $E=\{e_1,\ldots,e_s\}$ be a finite productivity set with $s\ge 1$ and $0<e_1<\cdots<e_s$, and let $P_{ij}$ be the probability of moving from $e_i$ to $e_j$. Suppose $u:(0,\infty)\to\mathbb R$ is continuously differentiable, strictly increasing, and strictly concave, with $u'(c)\to\infty$ as $c\downarrow 0$ and $u'(c)\to 0$ as $c\to\infty$. Write $x(a,e)=(1+r)a+we$ and $\psi(a,e)=u'(x(a,e))$, and let $I:(0,\infty)\to(0,\infty)$ be the inverse of $u'$. Give $E$ the discrete topology. Let $p:[0,\infty)\times E\to\mathbb R$ be continuous and nonincreasing in assets for each productivity state, with $p\ge\psi$ and $\sup_{a\ge 0,\,e\in E}|p(a,e)-\psi(a,e)|<\infty$. For each $a\ge 0$ and $1\le i\le s$, define $H_{a,i}(z)=\beta(1+r)\sum_{j=1}^{s}P_{ij}\,p(x(a,e_i)-I(z),e_j)$ for $z\ge\psi(a,e_i)$. Then there is exactly one $z\ge\psi(a,e_i)$ satisfying $z=\max\{H_{a,i}(z),\psi(a,e_i)\}$.

## Depends on

- [Bewley–Huggett–Aiyagari income-fluctuation problem](bewley-huggett-aiyagari-household-problem.md)

## Proof depends on

None.

## Sources

- Ömer T. Açıkgöz, "On the existence and uniqueness of stationary equilibrium in Bewley economies with production", Journal of Economic Theory 173 (2018), 18–55, doi:10.1016/j.jet.2017.10.006; April 2016 draft, MPRA Paper No. 71066, Appendix A, Lemma A.1, p. 24.
