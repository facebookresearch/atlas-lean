# Plays below a suboptimal node by HOO with given tie-breaking rules

Let $(P_{h,i})$ be a
tree of coverings of a measurable space $\mathcal X$ and $\ell$ a dissimilarity such that the
regions shrink geometrically with constants $\nu_1$, $\rho$, $\nu_2$, and let the mean-payoff
function $f$ of a Markov kernel from $\mathcal X$ to $[0, 1]$ be weakly Lipschitz with respect to
$\ell$, with $f^* = \sup_{\mathcal X} f$. Consider a run of HOO with parameters $\nu_1$ and
$\rho$ and with a tie-breaking rule given for each round, and let
$\Delta_{h,i} = f^* - \sup_{P_{h,i}} f$. For every node $(h, i)$ with
$\Delta_{h,i} > \nu_1 \rho^h$ and every $n \ge 1$, the expected number of rounds $t \le n$ in
which HOO plays a descendant of $(h, i)$ satisfies

$$
\mathbb E[T_{h,i}(n)] \le \frac{8 \log n}{(\Delta_{h,i} - \nu_1 \rho^h)^2} + 4.
$$

The run is the interaction (`interaction`) of the noisy evaluations given by the Markov kernel
`ν` with a strategy `π` whose kernels are those of HOO (`hoo`, a strategy by
`exists_strategy_kernel_eq_hoo`), for any point kernels `κ` and any tie-breaking rule `τ`, and
`T_{h,i}(n)` is the number of plays below `(h, i)` (`count`) among the nodes
`nodes ν₁ ρ τ (rewards η)` that HOO plays in the first `n` rounds of a history `η`. The
tie-breaking rules are given in advance, a child at each node in each round. The source breaks ties
with a fair coin at each tie, and its run has another law: in the first round, each child of the
root has expected count `1/2` in the source's run and `0` or `1` with given rules. The bound for
the source's run is `integral_count_coinRun_le` (in `HOORandomTies`), which follows from this one,
as this one holds for all tie-breaking rules. As in `ShrinksGeometrically`, $\rho^h$ is the real
power `ρ ^ (h : ℝ)`, and `log` is the natural logarithm. The source takes $\nu_1 > 0$,
$0 < \rho < 1$ and $\nu_2 > 0$; the statement holds for all real constants. The space is
nonempty, as its regions are. Rounds and indices are counted from `0`, as for `hoo`: the source's
node $(h, i)$ is the node `(h, i - 1)` of `Node 2`.

The source states: "Under Assumptions A1 and A2, for all suboptimal nodes $(h, i)$ with
$\Delta_{h,i} > \nu_1 \rho^h$, we have, for all $n \ge 1$,
$\mathbb E[T_{h,i}(n)] \le \frac{8 \ln n}{(\Delta_{h,i} - \nu_1 \rho^h)^2} + 4$" (Lemma 17,
p. 1681), and proves it from its Lemmas 14, 15 and 16 (pp. 1678–1681). The proof here departs from
that proof as follows. The B- and U-values that choose the node of round $t$ are those at the
end of round $t - 1$; the source writes them at time $t$, and this is corrected here. The source's
Lemma 16 bounds the probability that $U_{h,i}(t) > f^*$ and $T_{h,i}(t) > u$, with a union bound
over the values $u + 1, \dots, t$ of $T_{h,i}(t)$. The values at the end of round $t$ need the
larger event with $T_{h,i}(t) \ge u$; the version here bounds it, a strengthening of the source's
Lemma 16, with a union bound over $u, \dots, t$, which has at most $t$ terms as $u \ge 1$, so the
bound $t n^{-4}$ is unchanged. For $n = 1$, the source's
$u = \lceil 8 \ln n / (\Delta_{h,i} - \nu_1 \rho^h)^2 \rceil$ is $0$, outside its Lemma 16, which
asks $u \ge 1$; the bound holds there as there is at most one play, and this case is treated
apart. The concentration of the rewards below a node is proved by integrating the rewards round by
round in the construction of the interaction (`lintegral_exp_selectedSum_le_one`), where the source
uses optional skipping and the Hoeffding–Azuma inequality.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011), 1655–1695, Appendix A.1, Lemma 17 and its proof (pp. 1678–1682).
