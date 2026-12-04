# Checking a first token by prefix length

Equivalently, the nonempty lexeme `p` is
`w.take p.length`, it gets the label of the least-indexed rule matching it, and every prefix
obtained by taking at most `w.length` symbols that matches any rule has length at most
`p.length`.
