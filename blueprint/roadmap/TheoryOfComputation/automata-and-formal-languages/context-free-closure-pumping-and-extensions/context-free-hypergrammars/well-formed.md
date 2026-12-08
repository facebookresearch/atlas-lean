# Well Formed

Well-formed encoded hypergrammars: the start symbol is below the number of
nonterminals, and so is every rule's left-hand side; every symbol of a
right-hand side either has tag `0` and a payload with one entry per variable,
or has tag `A + 1` with `A` below the number of nonterminals and an empty
payload.
