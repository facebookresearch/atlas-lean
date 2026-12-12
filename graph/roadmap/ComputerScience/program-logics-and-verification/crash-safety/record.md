# Record

The contents of one block in the journaling model: `empty`; home contents
$\mathrm{contents}\ k\ v$, a block of kind `k` with value `v`; a transaction-begin record
$\mathrm{begin}\ i$; a payload record $\mathrm{payload}\ i\ u$, carrying update `u` of transaction
`i`; or a commit record $\mathrm{commit}\ i$. Journal slots and home addresses both hold such
values.
