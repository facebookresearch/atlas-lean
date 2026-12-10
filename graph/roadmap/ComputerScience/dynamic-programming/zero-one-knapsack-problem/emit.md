# Emitting the witness

Scans the witness vector at positions $0, \dots, k - 1$: one read and
one loop-control instruction per position, and for every set bit one instruction that links a new
cell holding that index in front of the output list (`Finset.cons`, constant time, with the proof
that the index is new because all earlier indices are smaller).
