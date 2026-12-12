# Agreement with the library's Shapley value

For a real game `v` read as the table
`S ↦ v(S)`, `(shapleyTable fun S => v.charFun ↑S).ret = List.ofFn (shapleyFormula v)`.
