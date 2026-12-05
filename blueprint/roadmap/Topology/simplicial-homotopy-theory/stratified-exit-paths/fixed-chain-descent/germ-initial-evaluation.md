# Initial evaluation of exit-path germs

Let $X\to P$ be conically stratified and let $a\leq b$ in $P$. The literal map

$$G_{a\leq b}(X)\longrightarrow\operatorname{Sing}(X_a)$$

obtained by evaluating a family at time $0$ is a Kan fibration. Neither paracompactness nor a chain condition on $P$ is assumed.

## Depends on

- [Germs of exit paths](exit-path-germs.md)
- [Conical stratification](../conical-stratification.md)
- [Kan complex](../../kan-complex.md)

## Proof

In a horn lifting problem, choose compatible representatives on all faces on a common positive time interval. This is possible because the horn and its overlap conditions are finite. Use the polyhedral identification of the pair (realized simplex, realized horn) with $(|\Delta^n|\times[0,1],|\Delta^n|\times\{0\})$. It comes from identifying the horn, a cone on the boundary of the missing face, with the bottom disk, and extending the matching boundary homeomorphism radially. There is thus a germ of a family given on the bottom and a prescribed initial map on the whole prism, with values in $X_a$.

Pull the open conical charts back along that initial map. A finite subdivision of $|\Delta^n|$ and of the unit interval puts each closed simplex-times-subinterval into a single chart under the initial map. Attach simplices after their faces, and for each simplex attach subintervals in order from zero. For a piece $K=\tau\times[s_0,s_1]$, the already attached part is $J=(\partial\tau\times[s_0,s_1])\cup(\tau\times\{s_0\})$. The data are given on $(K\times\{0\})\cup(J\times[0,\epsilon])$. After shrinking $\epsilon$, compactness of $J$ ensures they lie in the chart $Z\times C(Y)$ covering the initial image of $K$.

Retraction $K\to J$ extends the cone coordinate at each fixed time, because the given cone coordinate on $K\times\{0\}$ is constantly the apex. A retraction of $K\times[0,\epsilon]$ onto $(K\times\{0\})\cup(J\times[0,\epsilon])$ extends the $Z$ coordinate. For these retractions one may project along rays to the last point of the convex prism: take the origin of the rays interior in the simplex direction and beyond the upper interval face in each interval direction. Last intersection with the prism is continuous and fixes the displayed side and lower faces; none of the omitted upper faces can be a last exit face except along the retained boundary. The cone-coordinate extension preserves the positive-time label $b$ because it uses the retraction only on the parameter, not on time. Combining the two coordinates gives the extension on the piece, with the original values on every prescribed face. After finitely many pieces a common positive radius remains, so the resulting family defines the required germ.

## Sources

- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Lemma A.7.8, pp. 1437–1439, for the finite conical-prism extension proof and its two retractions.
- Peter J. Haine, [*On the homotopy theory of stratified spaces*](https://doi.org/10.24033/asens.2576), Ann. Sci. ENS 57 (2024), 351–384, §1.2.8 and its footnote, for the conical-stratification convention. The lifting argument above is for literal uniform-radius germs, not for an identified homotopy-link model.
