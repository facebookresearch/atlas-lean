# Consts of Expr

Embedding an `Expr` introduces no singleton relation constants; literals in selection
conditions are preserved (and are not counted by `consts`). Value equality is decidable.
