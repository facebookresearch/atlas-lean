# Simplicial Waldhausen categories and exact functors

A **full Waldhausen category** is a category with cofibrations and weak
equivalences satisfying the gluing axiom. A functor between Waldhausen
structures is **exact** if it takes zero objects to zero objects, preserves
cofibrations and weak equivalences, and takes each pushout square along a
cofibration to a pushout square. If the categories have selected zero objects,
**strict preservation of the chosen zero** additionally means that the image
of the selected zero is the selected zero of the target, not just isomorphic
to it.

Write $\Delta$ for the category on the nonempty finite ordinals $[n]=\{0<\cdots<n\}$ and
order-preserving maps. A **simplicial full Waldhausen category** is a functor
from $\Delta^{\mathrm{op}}$ to the category of full Waldhausen categories
and exact functors, in fixed universes. A map of such objects is a natural
transformation, with an exact component in every degree. With chosen zeros
and strict preservation, use the subcategory of exact functors preserving
those selected objects; in particular every simplex operator then preserves
the chosen zero strictly.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [The full Waldhausen gluing axiom](../../../../CategoryTheory/not-yet-classified/waldhausen-gluing-axiom.md)

- [Simplex category convention](../../../simplicial-homotopy-theory/simplicial-set.md)

## Sources

- F. Waldhausen, *Algebraic K-theory of spaces*, LNM 1126, Springer (1985), 318–419 — [§1.1, pp. 320–321, pointed exactness; §1.2, pp. 326–327, weak equivalences and gluing; §1.3, p. 329, simplicial objects with exact operators](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, *The K-book*, GSM 145, AMS (2013) — [II Definition 9.1.1 and IV Definitions 8.1 and 8.3.1, full structure, exactness and simplicial operators](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
