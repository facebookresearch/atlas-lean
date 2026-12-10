# Head reductions of Boolean PCF

$(\lambda x.M)\,V \to [V/x]M$ for a value $V$;
$\mathbf{if}\ \mathbf{true}\ \mathbf{then}\ M_1\ \mathbf{else}\ M_2 \to M_1$;
$\mathbf{if}\ \mathbf{false}\ \mathbf{then}\ M_1\ \mathbf{else}\ M_2 \to M_2$; and
$\mathbf{fix}(f, x, M) \to \lambda x.[\mathbf{fix}(f, x, M)/f]M$.
