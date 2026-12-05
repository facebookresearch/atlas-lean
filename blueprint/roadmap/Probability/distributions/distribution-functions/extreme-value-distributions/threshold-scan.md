# Extracting block maxima and strict threshold excesses

Fix a block size $b\ge1$, a block count $m\ge0$, a real threshold $u$ and an ordered record of exactly $mb$ real observations $x_0,\ldots,x_{mb-1}$. The scan below returns a list $B$ of block maxima and a list $E$ of excesses. Its postcondition is

$$
B_j=\max_{0\le r<b}x_{jb+r}\quad(0\le j<m),\qquad
E=(x_i-u:\ 0\le i<mb,\ x_i>u),
$$

where $B$ has length $m$ and $E$ lists the excess values from qualifying indices in increasing index order, with multiplicity.

## Procedure and invariant

Start with two empty lists. For block $j=0,\ldots,m-1$, set its running maximum to its first observation. Visit offsets $r=0,\ldots,b-1$ exactly once, including offset zero. Update the running maximum with $x_{jb+r}$; append $x_{jb+r}-u$ to the excess list only if $x_{jb+r}>u$. At the end of the block append its running maximum to $B$.

After processing the first $r+1$ entries of block $j$, $B$ lists the maxima of blocks $0,\ldots,j-1$ in order, the running maximum is the maximum of those $r+1$ entries, and $E$ lists the excesses from all qualifying indices seen so far, in input order and with multiplicity. Taking one maximum and performing one strict test preserves these assertions. Closing a block gives its prescribed $B_j$; induction over blocks gives both lists. No empty maximum is taken, even when $m=0$. An incomplete trailing block is not part of this input contract. No distribution or independence is assumed.

**Tie check.** For $b=3$, $u=6$ and $(6,8,8\mid1,4,5)$, the outputs are $(8,5)$ and $(2,2)$. Equality with the threshold is excluded, repeated observations are retained, and the second block contributes a maximum but no excess.

## Depends on

None.

## Proof depends on

None.

## Sources

- [QRM Tutorial, *Extreme value theory*, §5.1.4, division into blocks of equal size](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=16)
- [QRM Tutorial, *Extreme value theory*, §5.2.2, retaining the excesses in the record](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=27)
