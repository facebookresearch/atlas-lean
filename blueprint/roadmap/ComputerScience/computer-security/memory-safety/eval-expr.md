# Expression evaluation

Total evaluation of an expression in a state: a
variable not in the domain of the local store gives `nil`, constants evaluate
to themselves, operators evaluate through `evalBinop`, negation needs a
boolean, and `offset` extracts the offset of a pointer (else `nil`).
