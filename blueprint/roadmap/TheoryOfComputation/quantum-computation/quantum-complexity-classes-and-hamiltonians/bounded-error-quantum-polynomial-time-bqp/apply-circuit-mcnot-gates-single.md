# Basis states:

When the control list is nonempty, the ancilla list has `ctrls.length - 2`
entries, with none for one or two controls, the controls, target and ancillas are pairwise
distinct and below `N`, and the basis index has every ancilla bit equal to `0`, the basis vector
goes to the basis vector at the multiply-controlled NOT index. This basis case follows from the
general state theorem `applyCircuit_mcnotGates` and the involution `mcnotIndex_mcnotIndex`. The
ancilla bits of that index are separately `0` since the index changes no qubit other than the
target, by `qBit_mcnotIndex_of_ne` with distinctness and the clean hypothesis.
