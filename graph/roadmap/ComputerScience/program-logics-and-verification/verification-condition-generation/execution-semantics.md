# Execution Semantics

An execution relation and its safety and postcondition predicates, specified exactly
for each command constructor. Assignment updates its target to the value of its term in the
initial store; havoc succeeds with every integer at its target and with nothing else; a true
assertion or assumption preserves the store, while a false assertion fails and a false
assumption gives `magic`; a sequence continues only from a success of its first command and
otherwise propagates that command's failure or `magic`; a choice takes the union of the
outcomes of its two branches. `safe` means that no execution fails, and `correct` means safety
together with the postcondition on every successful final store; neither requires a
successful execution.
