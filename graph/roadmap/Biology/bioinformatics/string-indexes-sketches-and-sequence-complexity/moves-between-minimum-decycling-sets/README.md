# Moves between minimum decycling sets

- [Left companions](left-companions.md)
- [Right companions](right-companions.md)
- [F-move](f-move.md)
- [RF-move](rf-move.md)
- [Valid I-move](is-valid-imove.md)
- [Remaining path length](remaining-path-length.md)

## Arcs and companions

- [The two arc predicates agree](de-bruijn-adj-iff-is-de-bruijn-arc.md)
- [Arcs as suffix–prefix overlaps](de-bruijn-adj-iff-tail-eq-init.md)
- [Membership in the left companions](mem-left-companions-iff.md)
- [Membership in the right companions](mem-right-companions-iff.md)
- [Out-neighbours are right companions](de-bruijn-adj-iff-mem-right-companions.md)
- [In-neighbours are left companions](de-bruijn-adj-iff-mem-left-companions.md)
- [Companions form a complete bipartite block](de-bruijn-adj-cons-snoc.md)
- [Only homopolymers are both companions](cons-eq-snoc-iff.md)

## Rotation classes

- [A left and a right companion of the same letter are rotations](snoc-mem-tuple-rotation-orbit-cons.md)

## Minimum decycling sets have one word per rotation class

- [At most one word per rotation class](eq-of-mem-tuple-rotation-orbit.md)
- [Exactly one word per rotation class](exists-unique-mem-tuple-rotation-orbit.md)
- [The size of a minimum decycling set is the number of necklaces](ncard-eq.md)

## Proposition 1: existence of F-moves and RF-moves

- [A decycling set contains a right-companion set](exists-right-companions-subset.md)
- [A decycling set contains a left-companion set](exists-left-companions-subset.md)
- [Proposition 1 (existence of F-moves)](exists-left-companions-subset-and-right.md)

## Proposition 2: moves preserve minimum decycling sets

- [F-moves preserve decycling sets](f-move-2.md)
- [RF-moves preserve decycling sets](rf-move-2.md)
- [An F-move or I-move does not grow a set](ncard-f-move-le.md)
- [An RF-move does not grow a set covering the companions](ncard-rf-move-le.md)
- [Covering F-moves preserve minimum decycling sets](f-move-of-forall.md)
- [Proposition 2 (F-moves preserve minimum decycling sets)](f-move-3.md)
- [I-moves preserve minimum decycling sets](f-move-of-is-valid-imove.md)
- [RF-moves preserve minimum decycling sets](rf-move-3.md)
- [The RF-move undoes the F-move](rf-move-f-move.md)
- [The F-move undoes the RF-move](f-move-rf-move.md)

## Lemma 1: F-moves at different words commute

- [Lemma 1 (commutativity of F-moves)](f-move-comm.md)

## Window guarantee and remaining path length

- [Walks that avoid a decycling set repeat no vertex](injective-of-forall-not-mem.md)
- [A path that avoids a decycling set contains at most one right companion of a word](one-right-companion-on-a-path-avoiding-a-decycling-set.md)
- [Window guarantee if and only if decycling](is-decycling-set-iff-exists-hits-walks.md)
- [The remaining path length is the exact window](hits-walks-iff-remaining-path-length-lt.md)

## Proposition 7: effect of a move on the remaining path length

- [An F-move raises the remaining path length by at most one](remaining-path-length-f-move-le.md)
- [A valid F-move lowers the remaining path length by at most one](remaining-path-length-le-f-move.md)
- [An RF-move raises the remaining path length by at most one](remaining-path-length-rf-move-le.md)
- [A valid RF-move lowers the remaining path length by at most one](remaining-path-length-le-rf-move.md)
- [How far an I-move can lower the remaining path length](remaining-path-length-le-f-move-of-ncard.md)
- [Over a binary alphabet an I-move adds at most one right companion](ncard-right-companions-sdiff-le-one.md)
- [An I-move over the binary alphabet keeps about half the remaining path length](remaining-path-length-le-two-mul-f-move.md)
