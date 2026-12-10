# IMP command security typing over a partial order

Under policy $\Gamma : D \to SC$,
`PosetCmdSecure Γ k c` gives $c$ command type $k\,\mathrm{cmd}$. Skip has every command
type. An assignment to a location in $D$ has the location's command class if its expression
reads only locations in $D$ at or below that class. A sequence types both commands at its
class. A conditional types both branches at its class and a loop types its body at its class;
in each the guard reads only locations in $D$ at or below a class no greater than that command
class. Subsumption changes a command's class only downwards.
