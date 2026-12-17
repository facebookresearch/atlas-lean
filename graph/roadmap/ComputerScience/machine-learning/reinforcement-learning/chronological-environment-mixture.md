# Weighted mixture of chronological environments

For fixed finite nonempty action and percept alphabets, let $\mathcal M$ be the class of all lower semicomputable chronological conditional semimeasures on those alphabets. This class is countable because each member is specified by an enumeration of its strict rational cut. Given positive weights $(w_\nu)_{\nu\in\mathcal M}$ with $\sum_{\nu\in\mathcal M}w_\nu\le 1$, the mixture associated with these weights assigns to an action word $u$ and a percept word $v$ of the same finite length the cylinder weight

$$
\xi(v\parallel u)=\sum_{\nu\in\mathcal M}w_\nu\,\nu(v\parallel u).
$$

## Depends on

- [Lower semicomputable chronological conditional semimeasure](chronological-conditional-semimeasure.md)

## Proof depends on

None.

## Sources

- Jan Leike and Marcus Hutter, On the Computability of AIXI, Conference on Uncertainty in Artificial Intelligence (UAI), 2015, arXiv:1510.05572v1, Section 2.6, p. 6.
