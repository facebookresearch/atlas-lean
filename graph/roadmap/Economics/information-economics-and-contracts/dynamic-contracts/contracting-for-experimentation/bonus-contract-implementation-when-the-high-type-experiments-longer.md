# Bonus-contract implementation when the high type's efficient experimentation is longer

Suppose $\bar t_H > \bar t_L$, and let $t_L$ and $\mathbf l^L$ be as in [the optimal penalty contracts for that case](optimal-experimentation-contracts-when-the-high-type-experiments-longer.md). Then the second best can also be implemented with a menu of bonus contracts: the low type is offered $(t_L, \tilde W^L_0, \mathbf b^L)$ with

$$
b^L_t = \sum_{s=t}^{t_L} \delta^{s-t} \big(-l^L_s\big) \qquad (t = 1, \dots, t_L),
$$

where $\tilde W^L_0$ makes the low type's participation constraint bind, and the high type is offered a constant-bonus contract $(\bar t_H, \tilde W^H_0, b^H)$ for a suitable $\tilde W^H_0$ and some $b^H > 0$. In this menu each type's continuation utility at the beginning of every period of his own contract is nonnegative.

## Depends on

- [Optimal experimentation contracts when the high type's efficient experimentation is longer](optimal-experimentation-contracts-when-the-high-type-experiments-longer.md)

## Proof depends on

- [Optimal experimentation contracts when the high type's efficient experimentation is longer](optimal-experimentation-contracts-when-the-high-type-experiments-longer.md)
- [Every experimentation contract has equivalent penalty and bonus forms](experimentation-contracts-have-equivalent-penalty-and-bonus-forms.md)

## Sources

- M. Halac, N. Kartik and Q. Liu, "Optimal contracts for experimentation", *Review of Economic Studies* 83(3) (2016), 1040–1091, <https://doi.org/10.1093/restud/rdw013>: Section 5.1, Theorem 4 and formula (7); the source refers to the proof of Proposition 1. Notation: this page writes $\bar t_\theta$ for the first-best stopping time of type $\theta$ and $t_\theta$ for a second-best stopping time; the source writes these as $t^\theta$ and $\bar t^\theta$. Read in the authors' accepted manuscript (Warwick Research Archive Portal record 81646, dated January 13, 2016).
