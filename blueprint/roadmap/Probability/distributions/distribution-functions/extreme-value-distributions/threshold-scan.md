# Extracting block maxima and strict threshold excesses

Fix integers $b\ge1$ (block size), $m\ge0$ (block count), a real threshold $u$ and an ordered record of exactly $mb$ real observations $x_0,\ldots,x_{mb-1}$. Define the list $B$ of block maxima and the list $E$ of strict threshold excesses by

$$
B_j=\max_{0\le r<b}x_{jb+r}\quad(0\le j<m),\qquad
E=(x_i-u:\ 0\le i<mb,\ x_i>u),
$$

where $B$ has length $m$ and $E$ lists the excess values from qualifying indices in increasing index order, with multiplicity.

## Examples

For $m=0$ both lists are empty. For $m>0$ every block has at least one observation, so no empty maximum is needed. The input consists of complete blocks; the definition does not silently pad or discard a partial block. It makes no independence or distributional assumption.

**Tie check.** For $b=3$, $u=6$ and $(6,8,8\mid1,4,5)$, the outputs are $(8,5)$ and $(2,2)$. Equality with the threshold is excluded, repeated observations are retained, and the second block contributes a maximum but no excess.

## Depends on

None.

## Proof depends on

None.

## Sources

- [QRM Tutorial, *Extreme value theory*, §5.1.4, division into blocks of equal size](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=16)
- [QRM Tutorial, *Extreme value theory*, §5.2.2, the POT method, items 1–3: strict exceedances and their excesses](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=28)
