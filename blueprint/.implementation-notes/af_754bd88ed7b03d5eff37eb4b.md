# Implementation notes

## Retired scope source record

This record preserves the original scope and its source references. The successor article and its precise dependencies carry the expanded mathematics.

```json
{
  "path": "blueprint/roadmap/Topology/simplicial-homotopy-theory/quasi-category-foundations/model-structures-and-fibrations/marked-cartesian-model-structure.md",
  "id": "af_18ff1bae059b338a58219361",
  "base": "d5d261f0972b94044ee6a1ecba3874691bdb7f46",
  "seed": null,
  "pending": [],
  "not_ready": true,
  "annotation": {
    "id": "af_18ff1bae059b338a58219361",
    "subject": [
      {
        "type": "generic",
        "uri": "../roadmap/Topology/simplicial-homotopy-theory/quasi-category-foundations/model-structures-and-fibrations/marked-cartesian-model-structure.md"
      }
    ],
    "extensions": {
      "org.atlas-wiki": {
        "kind": "theorem"
      },
      "org.autoform": {
        "not_ready": true
      }
    }
  },
  "body_sha256": "55c178cc5915f646e4c057d8c4989366611984d7ab17063aef186ba1974a4131",
  "original_body": "# Cartesian model structure on marked simplicial sets over a base\n\nFor a small simplicial set S, marked simplicial sets over S have a left proper\ncombinatorial model structure whose cofibrations are underlying monomorphisms, whose\nweak equivalences are Cartesian equivalences, and whose fibrations lift every morphism\nthat is both a cofibration and a Cartesian equivalence.\n\n## Proof sketch\n\nThe source constructs a functorial marked replacement whose values are Cartesian\nfibrations and tests equivalences fibrewise. This makes the weak-equivalence class\naccessible with the required closure properties. The Kan mapping-object lifting test\ngives pushout stability, and maps lifting all cofibrations are Cartesian equivalences.\nThe combinatorial recognition criterion then gives the stated model.\n\n## Depends on\n\n- [Marked simplicial set](../quasi-categories-and-functors/marked-simplicial-set.md)\n- [Cartesian equivalence of marked simplicial sets](../quasi-categories-and-functors/cartesian-equivalence-of-marked-simplicial-sets.md)\n- [Marked anodyne morphism](marked-anodyne-morphism.md)\n\n## Expansion\n\n- The source uses its combinatorial model-recognition criterion, marked-anodyne lifting/product lemmas, Kan restriction-map Lemma3.1.3.6 and fibrewise equivalence Proposition3.1.3.5. Those individual model-development supports are a retained dependency frontier, rather than an inferred consequence of naming a model structure.\n\n## Sources\n\n- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition3.1.3.7, complete recognition/replacement proof.\n"
}
```

## Corrected parent retirement source record

```json
{
  "parent": "df120674a50d97ab494ffd4d2b0d33e6f5f139f6",
  "old_path": "blueprint/roadmap/Topology/simplicial-homotopy-theory/quasi-category-foundations/model-structures-and-fibrations/marked-cartesian-model-structure.md",
  "old_id": "af_18ff1bae059b338a58219361",
  "before_body": "# Cartesian model structure on marked simplicial sets over a base\n\nFor a small simplicial set S, marked simplicial sets over S have a left proper\ncombinatorial model structure whose cofibrations are underlying monomorphisms, whose\nweak equivalences are Cartesian equivalences, and whose fibrations lift every morphism\nthat is both a cofibration and a Cartesian equivalence.\n\n## Proof sketch\n\nThe source constructs a functorial marked replacement whose values are Cartesian\nfibrations and tests equivalences fibrewise. This makes the weak-equivalence class\naccessible with the required closure properties. The Kan mapping-object lifting test\ngives pushout stability, and maps lifting all cofibrations are Cartesian equivalences.\nThe combinatorial recognition criterion then gives the stated model.\n\n## Depends on\n\n- [Marked simplicial set](../quasi-categories-and-functors/marked-simplicial-set.md)\n- [Cartesian equivalence of marked simplicial sets](../quasi-categories-and-functors/cartesian-equivalence-of-marked-simplicial-sets.md)\n- [Marked anodyne morphism](marked-anodyne-morphism.md)\n\n## Expansion\n\n- The source uses its combinatorial model-recognition criterion, marked-anodyne lifting/product lemmas, Kan restriction-map Lemma 3.1.3.6 and fibrewise equivalence Proposition 3.1.3.5. Those individual model-development supports are a retained dependency frontier, rather than an inferred consequence of naming a model structure.\n\n## Sources\n\n- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 3.1.3.7, complete recognition/replacement proof.\n",
  "before_sha256": "de319f3805e2346a0a1c0c0c4db85ee3c7c3ee38634bf43515e5ae8e26f9a7b0",
  "before_annotation": {
    "id": "af_18ff1bae059b338a58219361",
    "subject": [
      {
        "type": "generic",
        "uri": "../roadmap/Topology/simplicial-homotopy-theory/quasi-category-foundations/model-structures-and-fibrations/marked-cartesian-model-structure.md"
      }
    ],
    "extensions": {
      "org.atlas-wiki": {
        "kind": "theorem"
      },
      "org.autoform": {
        "not_ready": true
      }
    }
  },
  "new_path": "blueprint/roadmap/Topology/simplicial-homotopy-theory/quasi-category-foundations/model-structures-and-fibrations/cartesian-model-structure-on-marked-simplicial-sets.md",
  "new_id": "af_754bd88ed7b03d5eff37eb4b"
}
```
