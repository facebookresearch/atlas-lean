# Conditional supports of the bid–ask exits under conditional full support

Let $(S_t)_{t \in [0, T]}$ be a continuous adapted $\mathbb R^d_{++}$-valued process with [conditional full support](conditional-full-support.md), let $\varepsilon \in (0, 1)$, and define $\tau_0 = 0$,

$$\tau_{n+1} = \inf\{t \ge \tau_n : S^i_t / S^i_{\tau_n} \notin ((1 + \varepsilon)^{-1}, 1 + \varepsilon) \text{ for some } i\} \wedge T,$$

$A_n = \{\tau_n = T\}$ and $\Delta_n = (S_{\tau_n} - S_{\tau_{n-1}}) 1_{\Omega \setminus A_n}$. Then for every $n \ge 1$, almost surely on $\Omega \setminus A_{n-1}$: $0$ lies in the interior of the convex hull of the support of the conditional distribution of $\Delta_n$ given $\mathcal F_{\tau_{n-1}}$, and $P(\Delta_n = 0 \mid \mathcal F_{\tau_{n-1}}) > 0$.

## Depends on

- [Conditional full support and consistent price systems](conditional-full-support.md)
- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Proof depends on

- [Conditional full support holds at stopping times](conditional-full-support-at-stopping-times.md)
- [Strong conditional full support](strong-conditional-full-support.md)
- [Positive step probabilities under conditional full support](positive-step-probabilities-under-conditional-full-support.md)
- [Strict separation of a point from a closed convex set](../../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/strict-separation-of-a-point-from-a-closed-convex-set.md)

## Proof

Write $\tau = \tau_{n-1}$, $D = \Omega \setminus A_{n-1} = \{\tau < T\}$, $m = \min_j S^j_\tau$ and $\eta = \varepsilon m / (8d)$, which is $\mathcal F_\tau$-measurable. By the linked lemma $S$ has strong conditional full support, so for every $\mathcal F_\tau$-measurable path $f$ starting at $S_\tau$, almost surely on $D$ the path $(S_{\tau + s})_{s \in [0, T - \tau]}$ stays within uniform distance $\eta$ of $f$ with positive conditional probability given $\mathcal F_\tau$.

1. *Staying inside.* For $f \equiv S_\tau$, every path in the tube has $|S^j_{\tau + s} - S^j_\tau| < \eta \le \varepsilon S^j_\tau / 8$, so each ratio $S^j / S^j_\tau$ stays in

    $$(1 - \varepsilon/8, 1 + \varepsilon/8) \subset ((1 + \varepsilon)^{-1}, 1 + \varepsilon).$$

    Then $\tau_n = T$ and $\Delta_n = 0$, so $P(\Delta_n = 0 \mid \mathcal F_\tau) > 0$ on $D$.

2. *Exiting through one face.* Fix $i$ and $z \in \{-1, 1\}$, and let $f^i(s) = S^i_\tau (1 + 2\varepsilon s / (T - \tau))^z$ and $f^j \equiv S^j_\tau$ for $j \ne i$. As in the one-asset lemma on [positive step probabilities](positive-step-probabilities-under-conditional-full-support.md), with radius $\eta \le \varepsilon S^i_\tau / 8$, coordinate $i$ of every path in the tube reaches $S^i_\tau (1 + \varepsilon)^z$ before time $T$ without reaching $S^i_\tau (1 + \varepsilon)^{-z}$, while the other coordinates stay strictly inside their bands, by step 1. So $\tau_n < T$, the exit happens through coordinate $i$, and $\Delta_n = c_{iz} + r$ with $c_{iz} = S^i_\tau ((1 + \varepsilon)^z - 1) e_i$, $r_i = 0$ and $|r_j| < \eta$ for $j \ne i$, so $|r| < \sqrt{d - 1}\, \eta$. Hence the conditional support of $\Delta_n$ contains a point $q_{iz}$ with $|q_{iz} - c_{iz}| \le \sqrt{d - 1}\, \eta$, almost surely on $D$.
3. *The origin is interior.* Let $v$ be a unit vector and choose $i$ with $|v_i| \ge 1/\sqrt d$ and $z$ the sign of $v_i$. Since

    $$|(1 + \varepsilon)^z - 1| \ge \varepsilon / (1 + \varepsilon) > \varepsilon / 2,$$

    $$v \cdot q_{iz} \ge |v_i|\, \frac{\varepsilon S^i_\tau}{2} - \sqrt{d - 1}\, \eta \ge \frac{\varepsilon m}{2 \sqrt d} - \frac{\sqrt{d - 1}\, \varepsilon m}{8 d} =: \rho > 0 .$$

    So the finite set $K = \{q_{iz}\}$ has $\max_{q \in K} v \cdot q \ge \rho$ for every unit $v$. The convex hull of $K$ is compact, as the image of a simplex under a continuous map, hence closed. If some $x$ with $|x| < \rho$ were outside it, [strict separation](../../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/strict-separation-of-a-point-from-a-closed-convex-set.md) would give a unit $v$ with $v \cdot x > \max_{q \in K} v \cdot q \ge \rho > |x|$, which is impossible. So the open ball of radius $\rho$ about $0$ lies in the convex hull of $K$, which is inside the convex hull of the conditional support.

The tube radius is chosen so that the exit points lie near the centres of the faces of the bid–ask cube.

## Expansion

As on the one-asset lemma, a proof needs the evaluation of conditional probabilities of path events with $\mathcal F_\tau$-measurable parameters through the regular conditional distribution, which has no separate page yet.

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Lemma A.2 and its proof.
