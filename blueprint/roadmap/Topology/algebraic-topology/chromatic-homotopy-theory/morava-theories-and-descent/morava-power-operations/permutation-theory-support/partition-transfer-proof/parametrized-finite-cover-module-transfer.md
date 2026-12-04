# The actual parametrized finite-cover module transfer

Let G≤H be finite groups and E a commutative (E∞) ring spectrum. In C=Fun(BH,Mod_E), put V=E[H/G] with its canonical permutation action. Its fold epsilon:V→E and finite-set diagonal Delta:V→V tensor_E V come from H/G→* and H/G→(H/G)×(H/G). With the actual dual D_EV, define tau:E→V as coevaluation, then the braiding to D_EV tensor V, then id tensor Delta, then evaluation tensor id. This is the parametrized E-transfer of the covering BG→BH. After homotopy orbits and the action-groupoid identification V_hH≃E_hG, it is the standard E-linear stable transfer E_hH→E_hG.

## Construction

The finite-cover fiber is H/G, a finite zero-dimensional manifold, so its E-suspension is dualizable. The displayed diagonal-trace formula is exactly the source parametrized transfer, not an identification based on underlying degree. Every structural map is in the H-action category: duality is its coherent pointwise duality, and the diagonal is induced by the actual H-set diagonal. Tensor distributivity identifies E[(H/G)×(H/G)] with V tensor_E V. ABG uses Fun(BH^op,Mod_E); inversion of groupoid arrows gives the fixed action convention. The source pushforward statement identifies the resulting orbit map with the ordinary E-module transfer.

## Depends on

- [coherent e module group action](../../permutation-action-models/coherent-e-module-group-action.md)
- [finite permutation e module](../../permutation-action-models/finite-permutation-e-module.md)
- [coherent action module dual](../../permutation-action-models/coherent-action-module-dual.md)
- [e module action homotopy orbits](../../permutation-action-models/e-module-action-homotopy-orbits.md)

## Proof depends on

- [action groupoid permutation colimit](../../permutation-action-models/action-groupoid-permutation-colimit.md)

## Sources

- M.Ando, A.J.Blumberg and D.Gepner, Parametrized spectra, multiplicative Thom spectra and the twisted Umkehr map, Geometry & Topology22(2018)3761–3825. — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/ABG22.pdf), §4.1 pp.3783–3784, explicit diagonal-trace construction, Lemma4.2 and Proposition4.3; orbit pushforward.
