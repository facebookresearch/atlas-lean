# Grp Cat Functor Internalization

For any category `C` and universe `w`, functors `C ⥤ GrpCat.{w}` are equivalent
to group objects in `C ⥤ Type w`: each bundled group is read as a group object in
`Type w` by `grpTypeEquivalenceGrp`, then the pointwise structure is internalized.
