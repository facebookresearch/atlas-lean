# Sheafified Restriction Adjunction

For `HasWeakSheafify J A`, `F.IsCocontinuous J K`, and
`F.op.HasPointwiseRightKanExtension P` for every `P : Cᵒᵖ ⥤ A`, the adjunction is
`F.sheafifiedRestriction A J K ⊣ F.sheafPushforwardCocontinuous A J K`.
Its unit at `P : Sheaf K A` has underlying map
`(F.op.ranAdjunction A).unit.app P.obj ≫ F.op.ran.map (toSheafify J (F.op ⋙ P.obj))`.
Its counit at `Q : Sheaf J A` has underlying map
`sheafifyLift J ((F.op.ranAdjunction A).counit.app Q.obj) Q.property`. The unit and counit satisfy
`L.map (unit.app P) ≫ counit.app (L.obj P) = 𝟙 _` and
`unit.app (R.obj Q) ≫ R.map (counit.app Q) = 𝟙 _`, for the displayed left and right functors
`L` and `R`. No site continuity or finite-limit preservation is assumed.
