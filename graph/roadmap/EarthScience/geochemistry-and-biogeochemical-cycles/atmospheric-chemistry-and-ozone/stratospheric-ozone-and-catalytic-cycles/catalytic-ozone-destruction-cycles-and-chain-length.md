# Catalytic odd-oxygen destruction cycles and chain length

In the two-step cycle $X + \mathrm{O_3} \to XO + \mathrm{O_2}$, $XO + \mathrm{O} \to X + \mathrm{O_2}$, the catalyst total $X_T = [X] + [XO]$ is conserved and, at partition steady state, odd oxygen is destroyed at rate $2X_TA_XB_X/(A_X + B_X)$ with $A_X = k_a[\mathrm{O_3}]$, $B_X = k_b[\mathrm{O}]$; in the reduced Chapman model any $X_T > 0$ lowers ozone strictly.

**Setting.** Add to the Chapman mechanism (photolysis frequencies $J_2, J_3 > 0$, coefficients $k_2, k_4 > 0$, fixed $[\mathrm{O_2}], [M] > 0$) a catalyst family $X$ and $XO$ (for example $\mathrm{NO}$ and $\mathrm{NO_2}$, $\mathrm{Cl}$ and $\mathrm{ClO}$, $\mathrm{OH}$ and $\mathrm{HO_2}$) reacting by

$$
X + \mathrm{O_3} \xrightarrow{k_a} XO + \mathrm{O_2}, \qquad XO + \mathrm{O} \xrightarrow{k_b} X + \mathrm{O_2}, \qquad \text{net: } \mathrm{O} + \mathrm{O_3} \to 2\,\mathrm{O_2},
$$

with $k_a, k_b > 0$ and no other reactions of $X$ or $XO$. On a sunlit state with $[\mathrm{O}], [\mathrm{O_3}] > 0$, write $A_X = k_a[\mathrm{O_3}] > 0$ and $B_X = k_b[\mathrm{O}] > 0$.

**Theorem.**

(1) *Partition.* $X_T = [X] + [XO] \ge 0$ is constant in time, and at partition steady state ($d[XO]/dt = 0$)

$$
[XO] = \frac{X_TA_X}{A_X + B_X}, \qquad [X] = \frac{X_TB_X}{A_X + B_X},
$$

so that, for an occupied family ($X_T > 0$), $[XO]/[X] = A_X/B_X$.

(2) *Loss rate.* At partition steady state the cycle destroys odd oxygen at the rate

$$
L_X = 2k_b[XO][\mathrm{O}] = \frac{2X_TA_XB_X}{A_X + B_X},
$$

and, for $X_T > 0$, each catalyst molecule completes on average $A_XB_X/(A_X + B_X)$ cycles per unit time. If, in addition, the family is removed into a reservoir at a first-order frequency $k_r > 0$ much smaller than $A_X$ and $B_X$, the chain length (steady cycle throughput divided by family removal throughput) is $A_XB_X/(k_r(A_X + B_X))$.

(3) *Reduced Chapman ozone.* Impose the reduced fast-partition relation of the Chapman model, $[\mathrm{O}] = r[\mathrm{O_3}]$ with $r = J_3/(k_2[\mathrm{O_2}][M])$, and steady odd oxygen, $2J_2[\mathrm{O_2}] = 2k_4[\mathrm{O}][\mathrm{O_3}] + L_X$. With $c = rk_ak_bX_T/(k_a + k_br) \ge 0$, the ozone concentration $y = [\mathrm{O_3}]$ is the unique positive root of $k_4ry^2 + cy - J_2[\mathrm{O_2}] = 0$,

$$
y = \frac{-c + \sqrt{c^2 + 4k_4rJ_2[\mathrm{O_2}]}}{2k_4r},
$$

which equals the reduced Chapman value $y_{\mathrm{C}} = \sqrt{J_2[\mathrm{O_2}]/(k_4r)}$ when $X_T = 0$, is strictly decreasing in $X_T$, and so is strictly below $y_{\mathrm{C}}$ for every $X_T > 0$.

*Proof.* (1) The two reactions only interconvert $X$ and $XO$, so $X_T$ has zero derivative. Setting $d[XO]/dt = A_X[X] - B_X[XO] = 0$ with $[X] + [XO] = X_T$ gives the product form, valid also at $X_T = 0$. (2) Each completed cycle removes one $\mathrm{O_3}$ and one $\mathrm{O}$, two odd oxygens; at partition steady state both steps run at the common rate $B_X[XO] = A_X[X]$, and substituting $[XO]$ gives $L_X$; dividing the cycle rate by $X_T$ gives the per-molecule rate, and dividing it by $k_r$ gives the chain length. (3) With $[\mathrm{O}] = ry$, $A_X + B_X = (k_a + k_br)y$, so $L_X/2 = cy$ and the odd-oxygen balance becomes the quadratic. Its left side is strictly increasing in $y > 0$ from $-J_2[\mathrm{O_2}]$ to $\infty$, so it has exactly one positive root, and raising $c$ raises the left side at every $y > 0$, which lowers the root; $c$ is strictly increasing in $X_T$.

Step (3) combines the catalyst partition with the externally imposed reduced Chapman partition, not with the full kinetic steady state of the Chapman equations. The rate-limiting step is the slower of the two, so $L_X \approx 2B_XX_T$ when $B_X \ll A_X$ and $L_X \approx 2A_XX_T$ when $A_X \ll B_X$; a small ratio $[\mathrm{O}]/[\mathrm{O_3}]$ alone does not decide which, because $k_b/k_a$ can be large. A newly injected catalyst molecule that starts as $X$ and is removed at the same frequency $k_r$ from either state completes $A_XB_X/(k_r(A_X + B_X + k_r))$ cycles on average, which approaches the chain length above when $k_r \ll A_X + B_X$. Because chain lengths are large, trace amounts of $\mathrm{NO_x}$ or chlorine, at parts per billion, can control ozone present at parts per million; this was the insight of Crutzen for nitrogen oxides and of Molina and Rowland for chlorine from chlorofluorocarbons.

## Depends on

- [Chapman fast-partition steady-state ozone equilibrium](chapman-steady-state-ozone-and-vertical-layer-peak.md)

## Proof depends on

- [Chapman fast-partition steady-state ozone equilibrium](chapman-steady-state-ozone-and-vertical-layer-peak.md)

## Sources

- P. J. Crutzen, The influence of nitrogen oxides on the atmospheric ozone content, Quart. J. Roy. Meteor. Soc. 96 (1970), 320–325, [DOI:10.1002/qj.49709640815](https://doi.org/10.1002/qj.49709640815)
- M. J. Molina and F. S. Rowland, Stratospheric sink for chlorofluoromethanes: chlorine atom-catalysed destruction of ozone, Nature 249 (1974), 810–812, [DOI:10.1038/249810a0](https://doi.org/10.1038/249810a0)
