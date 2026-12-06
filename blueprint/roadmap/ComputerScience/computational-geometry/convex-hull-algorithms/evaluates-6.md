# Evaluation along the reached path

Given input `x` and preceding results `r`
(newest first), a successful evaluation returns the reached leaf's label and the number of
vertices on its path, including the leaf. A computation must produce a defined value,
prepended to `r` for the child. A sign test evaluates only the selected child. Each
internal vertex adds one to the child's cost.
