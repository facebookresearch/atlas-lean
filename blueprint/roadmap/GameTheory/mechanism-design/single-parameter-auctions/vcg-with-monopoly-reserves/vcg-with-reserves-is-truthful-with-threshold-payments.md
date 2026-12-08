# VCG with reserves is truthful with threshold payments

In a [single-parameter environment](single-parameter-environments-and-vcg-with-reserves.md), for every reserve vector $r$ the mechanism $\mathrm{VCG}_r$ is truthful and individually rational. If bidder $i$ wins at the profile $v$ with winner set $W$, its payment is

$$p_i(v) = \max\Big\{r_i,\ \max_{S \in \mathcal F_r(v),\, i \notin S} \sum_{j \in S} v_j - \sum_{j \in W \setminus \{i\}} v_j\Big\},$$

where $\mathcal F_r(v)$ is the family of feasible sets of bidders other than $i$ that meet their reserves.

## Proof sketch

Fix $v_{-i}$ and let

$$
\theta_i = \max_{S \in \mathcal F_r(v), i \notin S} \sum_{S} v_j - \max_{S \in \mathcal F_r(v) \text{ with } i \text{ added}} \sum_{S \setminus \{i\}} v_j
$$

, both maxima over sets of bidders meeting their reserves. A bid $b \ge r_i$ wins if $b > \theta_i$ and loses if $b < \theta_i$, since raising $b$ raises the surplus of every set containing $i$ by the same amount; bids below $r_i$ lose. So $x_i(\cdot, v_{-i})$ is a nondecreasing $0$–$1$ function with threshold $\max\{r_i, \theta_i\}$, the threshold payment is its Myerson payment, and Myerson payments make a monotone rule truthful; a winner's bid is at least its threshold, so individual rationality holds. When $i$ wins with $W$, $W$ maximizes the surplus, so the second maximum equals $\sum_{W \setminus \{i\}} v_j$.

## Depends on

- [Single-parameter environments and VCG with reserves](single-parameter-environments-and-vcg-with-reserves.md)

## Proof depends on

- [Myerson payments make a monotone allocation rule incentive compatible](../../myerson-s-lemma-and-revenue-equivalence/myerson-payment-dsic.md)

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 2, the definition of VCG with reserve prices and its truthfulness.
