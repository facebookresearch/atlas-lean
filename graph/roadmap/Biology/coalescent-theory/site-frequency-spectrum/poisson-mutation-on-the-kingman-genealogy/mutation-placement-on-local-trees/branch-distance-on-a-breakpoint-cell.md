# Branch distance on a breakpoint cell

Fix a half-open interval $I=[a,b)\subseteq[0,1)$ with $a<b$ on which one local tree is
constant. Fix a branch with a nonempty proper descendant set $D$ and consecutive backward
time intervals $[t_j,t_{j+1})$, $0\le j<m$, where $m\ge1$ and $0\le t_0<\cdots<t_m$.
Its length is $\ell=t_m-t_0$. For a constant $c\ge0$, let the configurations on the
rectangles $I\times[t_j,t_{j+1})$ be independent Poisson point processes of intensity
$c\,dx\,dt$ on their respective rectangles.

Under $(x,t)\mapsto(x,D,t-t_0)$ their combined image is a Poisson point process of intensity

$$
c\,\mathbf 1_I(x)\mathbf 1_{(0,\ell)}(s)\,dx\,\delta_D\,ds,
$$

where $\delta_D$ is unit mass at the fixed label. Changing the inclusion of the finitely
many boundary lines in these rectangles does not change the law.

## Depends on

- [Poisson point process with finite intensity](../../../../../Probability/point-processes/poisson-point-processes/poisson-point-process.md)
- A local branch split at intermediate vertices with the same descendant set.

## Proof depends on

- [Mapping theorem](../../../../../Probability/point-processes/poisson-point-processes/map-map.md)
- [Restriction theorem](../../../../../Probability/point-processes/poisson-point-processes/map-restrict-pi.md)
- [Point counts of a Poisson point process are Poisson](../../../../../Probability/point-processes/poisson-point-processes/map-apply-eq-poisson-measure.md)
- Translation invariance of Lebesgue measure.

## Expansion

Check that the distance uses the start of the full branch, not the start of each piece.
Compare the half-open convention with the continuous placement law on a tree sequence.

## Sources

The translation statement is derived here. For the fixed-edge convention see F. Baumdicker
et al., *Efficient ancestry and mutation simulation with msprime 1.0*, Genetics 220(3) (2022),
iyab229, Appendix, Mutation generation, first two paragraphs.
