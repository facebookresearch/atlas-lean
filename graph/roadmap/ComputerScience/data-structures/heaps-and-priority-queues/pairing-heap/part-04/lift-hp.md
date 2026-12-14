# Lift Hp

For `{β : Type v}`, `c : β`, and `f : Hp α → β`, the function
`liftHp c f : Heap α → β` defined by `liftHp c f none = c` and
`liftHp c f (some h) = f h` for every `h : Hp α`.
(`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `lift_hp`.)
