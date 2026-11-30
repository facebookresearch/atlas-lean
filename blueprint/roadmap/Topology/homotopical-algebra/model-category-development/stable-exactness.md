# Stable exactness and long exact sequences

In a stable model category, develop functorial homotopy fibers and cofibers, the derived suspension/loop equivalence and distinguished triangles. Connecting maps and represented long exact sequences must be natural on maps of diagrams, with the signs and suspension conventions fixed. Finite homotopy limits and colimits agree in the stable sense; preservation results distinguish left, right and exact derived functors.

## Depends on

- [Stable models for general T-spectra](stable-spectrum-models.md)
- [Functorial factorization and replacement](functorial-replacements.md)
- [Derived mapping objects and stable invariants](derived-mappings.md)

## Expansion

Retain the following mathematical requirements and their distinct source hypotheses.

- **4.1** Provide functorial homotopy fibers, cofibers, homotopy limits, and homotopy colimits, together with suspension/loop adjunctions and their derived equivalence in a stable model.

- **4.2** distinguished fiber/cofiber triangles, Puppe sequences, connecting maps, and long exact sequences of represented homotopy groups are natural on maps of diagrams.

- **4.3** Prove that finite homotopy limits and colimits agree in the appropriate stable sense.

- **4.4** Include preservation criteria for derived functors.

## Source-specific criteria

### Pointed homotopy constructions and the circle action

For a pointed model category with its actual functorial factors and suitable projective/injective/Reedy diagram models, construct functorial homotopy fibers, cofibers, limits and colimits on the original diagram carriers. Keep all original zero maps, replacement arrows, caller cones/cocones and comparison legs. Identify derived mapping out of homotopy colimits and into homotopy limits with the corresponding homotopy limits of mapping spaces, under the stated diagram cofibrancy/fibrancy conditions. Construct the ordinary suspension/loop adjunction on the homotopy category, retaining its original cylinder/cofiber and path/fiber comparison maps.

When the pointed model category also has a compatible pointed simplicial or topological model action, construct the point-set Quillen endoadjunction by tensoring and cotensoring with the actual cofibrant circle. Identify its total derived adjunction with the same ordinary suspension and loop functors. A separately supplied Quillen endoadjunction may also be used when its specified derived comparison identifies it with ordinary suspension and loops; retain those comparison maps as additional inputs.

Hovey Definition 6.1.1 defines suspension and loops on Ho(C) through the framing-derived pointed simplicial action. Lemma 6.1.2 identifies their represented groups with the original homotopy-function-complex groups. The point-set Quillen statement uses the additional compatible model action and its actual circle tensor/cotensor.

### Natural stable triangles and signed connecting maps

Assume the actual derived ordinary suspension/loop adjunction is an equivalence in the pointed model C. Use its functorial homotopy fiber/cofiber constructions to obtain natural distinguished triangles and Puppe sequences. For every chosen represented homotopy generator and every integer, construct the actual connecting homomorphisms and the natural long exact sequence. Retain all diagram arrows, zero classes, source/target shifts and boundary signs; a family of unrelated objectwise isomorphisms is not the requested natural triangle.

### Finite stable square and biproduct comparisons

In the ordinary stable model above, a homotopy pushout square is a homotopy pullback square and conversely. Finite homotopy coproducts and products of the same specified family form the corresponding biproduct. Prove these comparisons naturally with the actual original square and family maps. This does not identify limits and colimits of arbitrary unrelated finite diagrams.

### Exact derived Quillen functors

For a Quillen adjunction between actual ordinary stable models, derive its two functors on all original morphisms. The left derived functor preserves homotopy-colimit/cofiber triangles and its natural suspension comparison; the right derived functor preserves homotopy-limit/fiber triangles and the loop comparison. Under ordinary stability the induced functors are exact. Include the actual derived units/counits and their naturality, and give the corresponding tensor/internal-Hom preservation results when those functors are Quillen.

### Related source criteria

- See [stable spectrum models](stable-spectrum-models.md#source-specific-criteria).

## References

- Mark Hovey, *Model Categories*, AMS, 1999.
- Philip S. Hirschhorn, *Model Categories and Their Localizations*, AMS, 2003.
