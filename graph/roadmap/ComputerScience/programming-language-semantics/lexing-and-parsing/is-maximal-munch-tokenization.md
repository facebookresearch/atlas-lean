# Full maximal-munch tokenization

The list of lexeme–label pairs tokenizes `w` if the
lexemes exhaust `w` and at each step the lexeme is a longest nonempty prefix of the remaining
input matching any of `rules`, with the label of the first rule matching that lexeme. The empty
output tokenizes exactly the empty input. A nonempty unmatched remainder is not a successful
full tokenization; a shorter match cannot be substituted to make the rest tokenize. The rule
list may be empty, regexes may match the empty word, and neither rules nor labels need be
distinct. Source: Egolf, Lasser, and Fisher, *Verbatim: A Verified Lexer Generator*, §II.C,
Fig. 4 (`Tokens` with empty unprocessed suffix).
