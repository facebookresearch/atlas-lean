# Base cochains act through endomorphisms of the parametrized unit

Let E be a commutative (E∞) ring spectrum and H a finite group. In \(\mathcal C=\operatorname{Fun}(BH,\operatorname{Mod}_E)\), the endomorphism spectrum of the constant unit E is \(F(\Sigma^\infty_+BH,E)\). Composition on its degree-zero homotopy is the cochain cup product. For G≤H and V=E[H/G], a class x in E^0BH acts on V by \(x\otimes_E1_V\); after the action-groupoid identification this is cup action by the restricted class on E^0BG.

## Proof sketch

The mapping spectrum between two constant E objects is the limit over BH of the constant E-linear mapping spectrum E. The unpointed suspension adjunction identifies that limit with E-cochains on BH. Composition is pointwise multiplication, which is the diagonal/cup product. The pullback to the action groupoid (H/G)//H corresponds to BG. Tensoring the natural unit endomorphism with the permutation module gives the pullback cochain action there. This is an action of base cochains, rather than merely scalar E0-linearity.

## Depends on

- [group delooping and action groupoid](../../permutation-action-models/group-delooping-and-action-groupoid.md)
- [coherent e module group action](../../permutation-action-models/coherent-e-module-group-action.md)
- [generalized cohomology](../../../../../stable-homotopy-theory/generalized-cohomology.md)
- [unpointed suspension spectrum adjunction](../../../../../stable-homotopy-theory/spectrum-models-and-adjunctions/unpointed-suspension-spectrum-adjunction.md)

## Proof depends on

- [action groupoid permutation colimit](../../permutation-action-models/action-groupoid-permutation-colimit.md)

## Expansion

Supply the actual enriched mapping-limit identification and its compatibility with the cochain diagonal and the action-groupoid pullback. The scalar E-module transfer alone does not discharge this base-cochain action constructor.

## Sources

- M. Ando, A. J. Blumberg and D. Gepner, Parametrized spectra, multiplicative Thom spectra and the twisted Umkehr map, Geometry & Topology22(2018)3761–3825. — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/ABG22.pdf), §4.1, printedpp3783–3784, the fiberwise trace and Proposition4.3 transfer over the base; §3 parametrized right-module/cohomology model, printedpp3779–3782.
