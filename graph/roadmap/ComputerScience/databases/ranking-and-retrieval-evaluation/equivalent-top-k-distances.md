# The equivalence class of Kendall and footrule distances on top lists

The following distance measures on top-$k$ lists are pairwise equivalent:

- $K_{\min},K_{\mathrm{avg}},K_{\mathrm{Haus}}$ and $K^{(p)}$ for each real $p\in[0,1]$;
- $F_{\min},F_{\mathrm{avg}},F_{\mathrm{Haus}}$ and $F^{(\ell)}$ for each real location $\ell>k$.

Here the minimum, average and Hausdorff versions use extensions to the
union of the two lists. For the family indexed by positive integers $k$,
write the location as $\ell=k+s$ with fixed real $s>0$. The two positive
comparison constants for any pair of measures may depend on their penalties
and offsets but not on $k$ or the lists.

## Depends on

- [Top lists and their extensions](top-k-list.md)
- [Distance measures on top lists](top-k-distance-measure.md)
- [Equivalence of distance measures on top lists](top-k-distance-equivalence.md)
- [Minimum rank distance over extensions](minimum-extension-distance.md)
- [Average rank distance over extensions](average-extension-distance.md)
- [Hausdorff rank distance over extensions](hausdorff-extension-distance.md)
- [Kendall distance with a penalty for missing pairs](kendall-penalty.md)
- [Footrule with a common rank for missing items](footrule-location.md)

## Proof depends on

- [Minimum Kendall distance uses zero penalty](minimum-kendall-zero-penalty.md)
- [Average and Hausdorff Kendall distances use half penalty](average-hausdorff-kendall.md)
- [Coincidence of the three extension footrules](extension-footrule-equality.md)
- [Comparing the minimum Kendall distance and minimum footrule](minimum-rank-distance-bounds.md)
- [Comparing the minimum footrule with location k plus one](minimum-footrule-bounds.md)
- [Changing the Kendall penalty](kendall-penalty-bounds.md)
- [Changing the missing rank in the footrule](footrule-location-bounds.md)

## Sources

- R. Fagin, R. Kumar and D. Sivakumar, [*Comparing Top $k$ Lists*](https://www.biz.uiowa.edu/faculty/nstreet/Fagin03.pdf), SIAM Journal on Discrete Mathematics 17(1), 2003, §3, p. 139, Definition 4.6, Theorem 5.1 and Theorem 5.3, pp. 148-150.
