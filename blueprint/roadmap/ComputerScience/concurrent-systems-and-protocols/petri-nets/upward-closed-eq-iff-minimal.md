# Upward-closed sets of markings are determined by their minimal elements

Two upward-closed sets of markings of an ordinary Petri net with finitely many
places and transitions are equal if and only if they have the same minimal markings.
Upward closure means that membership is preserved when token counts increase
placewise. A minimal marking belongs to the set and has no distinct member of the
set below it placewise; these are Mathlib's `IsUpperSet` and `Minimal` predicates.

## Sources

- J. Esparza, *Petri Nets*, lecture notes, Technical University of Munich, version of 18 June 2019, Definition 3.2.13 and the observation following it, p. 60, https://archive.model.in.tum.de/um/courses/petri/SS2019/PNSkript.pdf.
