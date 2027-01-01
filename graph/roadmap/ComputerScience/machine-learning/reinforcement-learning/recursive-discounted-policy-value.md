# Recursive discounted policy value

Let $\nu$ be a lower semicomputable chronological conditional semimeasure on finite nonempty alphabets $\mathcal A$ and $\mathcal E$, and let each percept $e\in\mathcal E$ have reward $r(e)\in[0,1]$. A policy is a function $\pi:(\mathcal A\times\mathcal E)^*\to\mathcal A$. Let $(\gamma_i)_{i\ge1}$ be a nonnegative summable discount sequence with a $\Sigma^0_1$ strict rational cut, and put $\Gamma_t=\sum_{i=t}^{\infty}\gamma_i$. For $t\ge1$, write $h=((a_1,e_1),\ldots,(a_{t-1},e_{t-1}))$ for the given history. Write $a_{1:k}$ and $e_{1:k}$ for the first $k$ actions and percepts, and $a_{<t}$ and $e_{<t}$ for their prefixes of length $t-1$. When $\Gamma_t>0$ and $\nu(e_{<t}\parallel a_{<t})>0$, the recursive discounted value of $\pi$ at $h$ is

$$
W_\nu^\pi(h)=\frac{1}{\Gamma_t}\sum_{k=t}^{\infty}\sum_{(e_t,\ldots,e_k)\in\mathcal E^{k-t+1}}\gamma_k r(e_k)\,\frac{\nu(e_{1:k}\parallel a_{1:k})}{\nu(e_{<t}\parallel a_{<t})}.
$$

In each summand, the actions before $t$ are fixed by $h$, and $a_i$ for $t\le i\le k$ is the action prescribed by $\pi$ on the history through cycle $i-1$. If $\Gamma_t=0$, the value is zero. For positive discount tails, the formula is restricted to histories of positive cylinder weight.

## Depends on

- [Lower semicomputable chronological conditional semimeasure](chronological-conditional-semimeasure.md)
- [The arithmetical class $\Sigma_n$](../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

None.

## Sources

- Jan Leike and Marcus Hutter, On the Computability of AIXI, Conference on Uncertainty in Artificial Intelligence (UAI), 2015, arXiv:1510.05572v1, Assumption 3 and Definition 20, pp. 6 and 16.
