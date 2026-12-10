# Uncertainty quantifier of estimated Bellman backups in an episodic MDP

Let $M$ be an
episodic Markov decision process with a finite set of states $S$, a finite set of actions $A$ and
horizon $H$, with rewards $r_h(x, a) \in [0, 1]$, transition probabilities $P_h(x' \mid x, a)$ and
Bellman operators $(\mathbb{B}_h f)(x, a) = r_h(x, a) + \sum_{x'} P_h(x' \mid x, a)\, f(x')$. Let
$P$ be a measure on a measurable space $\Omega$ and, for each $\omega \in \Omega$ and stage
$h = 1, \ldots, H$, let $\widehat V_{h+1}(\omega) : S \to \mathbb{R}$ be an estimate,
$(\widehat{\mathbb{B}}_h \widehat V_{h+1})(\omega) : S \times A \to \mathbb{R}$ an estimated
backup and $\Gamma_h(\omega) : S \times A \to \mathbb{R}$ a penalty, as an algorithm builds them
from the data. For $\xi \in \mathbb{R}$, the penalties form a $\xi$-uncertainty quantifier with
respect to $P$ if $\xi \in (0, 1)$ and the event

$$\mathcal{E} = \big\{\omega : |(\widehat{\mathbb{B}}_h \widehat V_{h+1})(\omega)(x, a) -
(\mathbb{B}_h \widehat V_{h+1}(\omega))(x, a)| \le \Gamma_h(\omega)(x, a)
\text{ for all } x \in S,\ a \in A,\ h = 1, \ldots, H\big\}$$

satisfies $P(\mathcal{E}) \ge 1 - \xi$. Here $P(\mathcal{E})$ is the outer measure, defined also
when $\mathcal{E}$ is not measurable. The stages are numbered from $0$: `V ω h.succ` is the
estimate at the stage after the stage `h : Fin H`.

## Sources

- Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021, PMLR 139:5084–5096; arXiv:2012.15085v3, Section 4.1, Definition 4.1, with $P$ the joint distribution $P_{\mathcal D}$ of the data collecting process.
