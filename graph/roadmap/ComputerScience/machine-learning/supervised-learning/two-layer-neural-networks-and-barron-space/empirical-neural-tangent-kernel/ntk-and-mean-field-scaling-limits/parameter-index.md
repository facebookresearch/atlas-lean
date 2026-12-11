# Parameter Index

A parameter index consists of an affine-layer index `l : Fin (L + 1)`, a receiving-unit
index in level `l + 1`, and an optional incoming-unit index in level `l`.
The last component `none` denotes a bias; `some j` denotes the weight from incoming unit `j`.
