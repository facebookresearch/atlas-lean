# Best-first search mode

Tree search keeps every child. Graph search tracks the cheapest
arrival per state and permits reinserting a closed state on a strict cost improvement exactly when
`reopen` is true.
