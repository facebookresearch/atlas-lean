# Has Extension With Index

A valuation extension with specified positive ramification index.

`HasExtensionWithIndex vK vL e` asserts `0 < e` together with the exact
restriction formula `vL (algebraMap K L x) = vK x ^ e` for every base
element `x`.  Arguments are base-first: `vK`, then `vL`, then `e`.
