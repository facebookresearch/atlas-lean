# Target prediction loss from source covariate weights

To transport the loss of a fixed predictor, a change in the frequency of inputs can be corrected by an input-density ratio. That ratio cannot correct a change in what the label means at the same input.

**Theorem (importance-weighted risk under covariate shift).** Under source law $P$ and target law $Q$, let $X\in\mathbb R^d$ have respective densities $p_X,q_X$ with respect to Lebesgue measure and let $Y\in\{0,1\}$. Assume $Q_X\ll P_X$ and choose a common version of the conditional label law on the target support (the two conditional laws agree $Q_X$-almost everywhere). Fix a measurable predictor $f$ and a measurable **nonnegative** loss $L=\ell(X,Y,f(X))$ with finite target mean. Let the finite importance ratio be $w(x)=q_X(x)/p_X(x)$ where $p_X(x)>0$, set to zero on source-null exceptions. With these almost-everywhere conventions,

$$
\mathbb E_Q[L]=\mathbb E_P[w(X)L].
$$

## Proof

Integrate the conditional mean loss at $x$ against $q_X(x)$. On the target support that conditional mean is the same under $P$. Substitute $q_X=w p_X$ and integrate under the source feature law. Where $q_X=0$ there is no contribution; absolute continuity ensures no target mass is lost where $p_X=0$. This is a population identity, not a guarantee that large weights can be estimated precisely.

## Expansion: the finite-table version

For the course exercise, replace the continuous feature law by masses on a finite alphabet. This is a derived calculation. For any bounded real loss, let $m(x)$ be its source conditional mean where $p_x=P(X=x)>0$ and zero elsewhere. With the same support and conditional-law assumptions and $q_x=Q(X=x)$, the target mean is $\sum_x q_xm(x)=\sum_{x:p_x>0}p_x(q_x/p_x)m(x)$. The last expression is the weighted source mean, for signed as well as nonnegative loss because all the sums are finite.

## Two failure tests

Let the forecast be identically zero and use squared error. If the source sees only $x=a$, a target-only $x=b$ can have all labels zero or all one with identical source evidence. If both populations put all mass at $a$ but the label changes from always zero to always one, every weight is one and target risk changes from zero to one. Support alone is not enough.

## Depends on

None.

## Proof depends on

- [Change of measure for importance weights](../../monte-carlo-and-variational-inference/monte-carlo-and-importance-sampling/integral-weight-mul.md), applied to the source conditional mean loss on the feature space.

## Sources

- [Berkeley STAT 260, Lecture 20, Assumption 1.1 and §1.1](https://www.stat.berkeley.edu/~jsteinhardt/stat260/notes/lect20.pdf), eq. (3) for the fixed-predictor risk identity and eqs. (5)–(7) for cancellation of the common conditional law. The discussion before §1.1 identifies the support problem.
- Sugiyama, Krauledat and Müller, [“Covariate Shift Adaptation by Importance Weighted Cross Validation”](https://www.jmlr.org/papers/volume8/sugiyama07a/sugiyama07a.pdf), JMLR (2007), §2.1, eqs. (1)–(3), and §3, proof of Lemma 1, for the nonnegative loss, real feature densities and importance ratio. The display above concerns the risk identity, not the paper's leave-one-out estimator.
