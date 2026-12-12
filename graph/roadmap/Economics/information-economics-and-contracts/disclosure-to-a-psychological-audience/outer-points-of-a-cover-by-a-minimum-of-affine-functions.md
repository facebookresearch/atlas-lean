# Outer points of the cover defined by a minimum of affine functions

In [an agent with psychological preferences](agent-with-psychological-preferences.md), let $\Theta$ be finite, let $f$ be the pointwise minimum of finitely many affine functions $f_i : \Delta \Theta \to \mathbb{R}$, $i \in I$, and let $\mathcal C = \{C_i : i \in I\}$ with $C_i = \{\nu : f(\nu) = f_i(\nu)\}$, as in [the method of posterior covers](method-of-posterior-covers.md). For $\nu^* \in \Delta \Theta$ let

$$
S(\nu^*) = \Big\{ \nu \in \Delta \Theta : \operatorname{supp}(\nu) \subseteq \operatorname{supp}(\nu^*) \text{ and } f_j(\nu) = f(\nu) \text{ for every } j \in \arg\min_{i \in I} f_i(\nu^*) \Big\} .
$$

Then $\nu^*$ is an outer point of $\mathcal C$ if and only if $S(\nu^*) = \{\nu^*\}$.

## Proof sketch

Write $\hat\Theta = \operatorname{supp}(\nu^*)$ and $J = \arg\min_i f_i(\nu^*)$; always $\nu^* \in S(\nu^*)$. If $\nu \in S(\nu^*)$ with $\nu \ne \nu^*$, then for small $\epsilon > 0$ the point $\nu' = \nu^* - \epsilon(\nu - \nu^*)$ lies in $\Delta \hat\Theta$, all $f_j$ with $j \in J$ agree at $\nu'$ by affinity, and $\nu^*$ is interior to the segment from $\nu$ to $\nu'$. Since $f_i(\nu^*) > f(\nu^*)$ for $i \notin J$, moving $\nu$ and $\nu'$ closer to $\nu^*$ keeps $f = f_j < f_i$ at both for $j \in J$ and $i \notin J$, so both lie in $C_j$ and $\nu^*$ is not an extreme point of $C_j$. Conversely, if $\nu^* \in C_i$ is not an extreme point of $C_i$, a nontrivial segment $L \subseteq C_i$ has $\nu^*$ in its interior; every point of $L$ has support in $\hat\Theta$, since $\nu^*$ is a proper convex combination of the end points, and $f_i = f$ on $L$. For $j \in J$ the affine function $f_j - f_i$ is nonnegative on $L$, because $f \le f_j$, and vanishes at the interior point $\nu^*$, so it vanishes on $L$. Hence $L \subseteq S(\nu^*)$, and $S(\nu^*) \ne \{\nu^*\}$.

## Depends on

- [The method of posterior covers](method-of-posterior-covers.md)

## Proof depends on

None: the proof uses only affinity and the definitions.

## Sources

- E. Lipnowski and L. Mathevet, "Disclosure to a psychological audience", *American Economic Journal: Microeconomics* 10(4) (2018), 67–93, <https://doi.org/10.1257/mic.20160247>: Appendix C, Lemma 4 and its proof. Read in the published version.
