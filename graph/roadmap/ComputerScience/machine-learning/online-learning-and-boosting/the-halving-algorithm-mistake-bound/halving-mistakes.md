# Mistakes of the halving algorithm

For a finite concept class $C$, starting from the
labelled history, process the remaining examples in order. Count one whenever the halving
prediction, computed from the version space of $C$ on the history, disagrees with the next label,
then append that example to the history. An empty remaining sequence contributes zero.
