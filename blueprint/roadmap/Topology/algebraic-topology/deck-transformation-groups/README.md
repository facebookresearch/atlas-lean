# Deck transformation groups

- [Monodromy deck smul](monodromy-deck-smul.md)
- [Deck eq of smul eq](deck-eq-of-smul-eq.md)
- [Is Quotient Covering Map deck](is-quotient-covering-map-deck.md)
- [Is Quotient Covering Map deck iff](is-quotient-covering-map-deck-iff.md)

## Monodromy and the subgroups `p_* π₁(E, e)`

- [Mem range map Of Eq iff monodromy eq](mem-range-map-of-eq-iff-monodromy-eq.md)
- [Exists monodromy eq](exists-monodromy-eq.md)
- [Exists deck smul eq iff](exists-deck-smul-eq-iff.md)
- [Forall exists deck smul eq iff normal](forall-exists-deck-smul-eq-iff-normal.md)

## Universal coverings

- [Exists deck smul eq](exists-deck-smul-eq.md)

## Fundamental groups and deck groups

- [Is Quotient Covering Map deck of normal](is-quotient-covering-map-deck-of-normal.md)
- [Quotient Range Mul Equiv Deck](quotient-range-mul-equiv-deck.md)
- [Quotient Range Mul Equiv Deck mk smul](quotient-range-mul-equiv-deck-mk-smul.md)
- [Is Quotient Covering Map deck of simply Connected Space](is-quotient-covering-map-deck-of-simply.md)
- [Fundamental Group Mul Equiv Deck](fundamental-group-mul-equiv-deck.md)
- [Fundamental Group Mul Equiv Deck smul](fundamental-group-mul-equiv-deck-smul.md)

## A transitive subgroup need not be the full deck group.

Take the fibre product of two copies of $z\mapsto z^2$ on the unit circle. Its points satisfy $w^2=z^2$, so it consists of two circles, $w=z$ and $w=-z$, each projecting by $(z,w)\mapsto z^2$. Changing the two coordinate signs independently gives an abelian group of order four acting transitively on each fibre.

On each circle a deck transformation must send $z$ to $z$ or $-z$: their ratio is continuous with values in $\{1,-1\}$. One can flip just the first circle and fix the second pointwise. Swapping the circles conjugates that flip to the flip on the second. Either permutation and either sign on each circle work, so the full deck group is $(C_2\times C_2)\rtimes C_2$ with the two factors interchanged: the dihedral group of order eight.

Connected **total spaces** also matter for the commutator cover. Over a point it is one point. The two-point cover has full deck group $C_2$ and covers every connected cover of the point, but is not the commutator cover. Conversely, one point cannot cover two surjectively. The factor required here is a surjective covering map over the base, not just a map over it. See Paulin's [2026 midterm, I(2–3) and II(3), pp.381–382](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=381); the [key, p.445](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=445), proves factorisation for connected abelian targets.

## Sources

[Tau Ceti, *Roadmap: universal covers*, Stage 2, item 8](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/Completed/UniversalCovers/README.md#L111-L124). For a connected cover corresponding to a subgroup $H$, the roadmap describes its deck group as the normaliser quotient $N(H)/H$. The square-cover fibre product above is disconnected: its full deck group also contains maps that exchange the two components.
